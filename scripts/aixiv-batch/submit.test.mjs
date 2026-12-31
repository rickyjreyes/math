import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { createHash } from 'node:crypto';
import { pdfAsset, payload, quickFields, validateDry, possibleDuplicates, publishOne, rows, known, priorityRows, disclosureText } from './submit.mjs';
const p=rows.find(x=>x.id==='localized-gradient-energy-e68');
const hold=rows.find(x=>x.id==='spectral-energy-concentration-e62');
const unknown=rows.find(x=>x.id==='s004-complex-scalar-constraint-count');
const fields=quickFields(p);
const validDry = {ok:true,dry_run:true,resolved:{title:p.title,authors:p.authors,abstract:p.abstract},sessions_would_attach:[]};
const now=()=>Date.parse('2027-01-01T00:00:00Z');
function setup(answers, {dry=validDry, duplicates=[], rejectPublish=false, ledger={}}={}){
 const calls=[],writes=[];
 const rl={question:async()=>{assert.ok(answers.length,'unexpected prompt');return answers.shift();}};
 const opts={quick:true,batch:true,now,assetsFn:()=>({source:Buffer.from('source'),pdf:Buffer.from('%PDF-test')}),readLedgerFn:()=>ledger,writeLedgerFn:l=>writes.push(structuredClone(l)),requestFn:async(url,o)=>{
  calls.push({url,o});
  if(url.startsWith('/papers?q='))return duplicates;
  if(url==='/submit?dry_run=1')return dry;
  if(url==='/submit'){if(rejectPublish)throw Error('simulated timeout');return {aixiv_id:'TEST',abs_url:'https://aixiv.online/abs/TEST'};}
  if(url==='/papers/TEST')return {license:fields.license};
  throw Error('Unexpected request '+url);
 }};
 return {rl,opts,calls,writes};
}
test('quick selection and known publications',()=>{
 assert.equal(rows.length,32);
 assert.ok(rows.every(x=>['2026-10-26','2026-12-30'].includes(x.manuscript_date)&&x.reference_count>0&&x.manuscript_date_basis));
 assert.equal(rows.filter(x=>x.bibliographic_revision==='2026-12-30').length,21);
 assert.equal(rows.filter(x=>x.hold_reasons.length).length,10);
 assert.equal(fields.authors,'Richard J. Reyes');
 assert.equal(fields.license,'CC BY-NC-ND 4.0');
 assert.equal(quickFields(hold),null);assert.equal(quickFields(unknown),null);
 assert.equal(rows.filter(x=>quickFields(x)&&!known(x)).length,6);
 assert.equal(known(rows[0]).aixiv_id,'2612.13233');
 assert.equal(known(rows[1]).aixiv_id,'2612.13256');
 assert.equal(rows.filter(known).length,12);
 assert.equal(known(rows.find(x=>x.id==='E14-full-proof')).aixiv_id,'2612.13260');
});
test('dry-run rejects missing or changed fields/no dry run/sessions, allows omitted license with warning',()=>{
 assert.equal(validateDry(validDry,fields),false);
 assert.equal(validateDry({...validDry,resolved:{...validDry.resolved,license:fields.license}},fields),true);
 for(const d of [{...validDry,dry_run:false},{...validDry,resolved:{...validDry.resolved,authors:'Other'}},{...validDry,resolved:{...validDry.resolved,license:'CC BY 4.0'}},{...validDry,sessions_would_attach:['test']},{...validDry,resolved:{}}])assert.throws(()=>validateDry(d,fields));
});
test('known paper, hold, pending receipt, duplicate and declined validation never post',async()=>{
 for(const item of [rows[0],rows[1],hold]){const a=setup([]);assert.equal(await publishOne(item,a.rl,a.opts),'skip');assert.equal(a.calls.length,0);}
 const pending=setup([],{ledger:{[p.id]:{status:'pending'}}});assert.equal(await publishOne(p,pending.rl,pending.opts),'skip');assert.equal(pending.calls.length,0);
 const dupe=setup([],{duplicates:{papers:[{title:p.title}]}});assert.equal(await publishOne(p,dupe.rl,dupe.opts),'skip');assert.equal(dupe.calls.length,1);
 const skip=setup(['']);assert.equal(await publishOne(p,skip.rl,skip.opts),'skip');assert.equal(skip.calls.length,2); // new and previous title
 const renamed=setup([],{duplicates:{papers:[{title:p.previous_title}]}});assert.equal(await publishOne(p,renamed.rl,renamed.opts),'skip');assert.equal(renamed.calls.length,2);
});
test('dry run never publishes without exact paper-specific phrase',async()=>{
 const a=setup(['DRY RUN','PUBLISH wrong']);assert.equal(await publishOne(p,a.rl,a.opts),'skip');
 assert.equal(a.calls.filter(c=>c.url==='/submit').length,0);assert.equal(a.writes.length,0);
 const b=setup(['DRY RUN'],{dry:{...validDry,dry_run:false}});await assert.rejects(()=>publishOne(p,b.rl,b.opts));assert.equal(b.calls.filter(c=>c.url==='/submit').length,0);
});
test('manual declaration required when original model unknown',async()=>{
 const a=setup(['','']);assert.equal(await publishOne(unknown,a.rl,a.opts),'skip');assert.equal(a.calls.length,new Set([unknown.title,unknown.previous_title]).size);
});
test('EDIT returns to detailed mode and decline prevents upload',async()=>{
 const a=setup(['EDIT','','']);assert.equal(await publishOne(p,a.rl,a.opts),'skip');assert.equal(a.calls.length,2);
});
test('exact approval sends same bytes and metadata, saves pending then published; no traces',async()=>{
 const a=setup(['DRY RUN','PUBLISH '+p.id]);assert.equal(await publishOne(p,a.rl,a.opts),'published');
 const dry=a.calls.find(c=>c.url==='/submit?dry_run=1').o.body, real=a.calls.find(c=>c.url==='/submit').o.body;
 assert.equal(dry.get('dry_run'),'1');assert.equal(real.has('dry_run'),false);
 for(const [k,v] of real.entries()){if(typeof v==='string')assert.equal(dry.get(k),v);else assert.deepEqual(await v.arrayBuffer(),await dry.get(k).arrayBuffer());}
 assert.equal(real.has('trace'),false);assert.equal(real.get('authors'),'Richard J. Reyes');assert.equal(real.get('license'),fields.license);
 assert.equal(a.writes[0][p.id].status,'pending');assert.equal(a.writes[1][p.id].status,'published');
});
test('ambiguous POST keeps pending and does not retry',async()=>{
 const a=setup(['DRY RUN','PUBLISH '+p.id],{rejectPublish:true});await assert.rejects(()=>publishOne(p,a.rl,a.opts));
 assert.equal(a.calls.filter(c=>c.url==='/submit').length,1);assert.equal(a.writes.at(-1)[p.id].status,'pending');
});
test('rate limit blocks another publication before any network call',async()=>{
 const a=setup([],{ledger:{old:{status:'published',finished_at:'2026-12-31T23:59:59Z'}}});await assert.rejects(()=>publishOne(p,a.rl,a.opts),/ten minutes/);assert.equal(a.calls.length,0);
});
test('defaults mode validates automatically but requires exactly one paper-specific publication confirmation',async()=>{
 const a=setup(['PUBLISH '+p.id]);
 assert.equal(await publishOne(p,a.rl,{...a.opts,defaults:true}),'published');
 const dry=a.calls.find(c=>c.url==='/submit?dry_run=1').o.body;
 const real=a.calls.find(c=>c.url==='/submit').o.body;
 assert.equal(real.get('license'),'CC BY-NC-ND 4.0');
 assert.equal(real.get('authors'),'Richard J. Reyes');
 assert.equal(real.get('process_summary'),dry.get('process_summary'));
 assert.ok(real.get('process_summary').includes('Recorded AI/provenance declaration:'));
 assert.equal(real.has('trace'),false);
});
test('defaults never submits a hold, unknown AI provenance, recorded paper, duplicate, declined or failed validation',async()=>{
 for(const item of [rows[0],rows[1],hold,unknown]){
  const a=setup([]);assert.equal(await publishOne(item,a.rl,{...a.opts,defaults:true}),'skip');assert.equal(a.calls.length,0);
 }
 const a=setup(['quit']);assert.equal(await publishOne(p,a.rl,{...a.opts,defaults:true}),'quit');assert.equal(a.calls.filter(c=>c.url==='/submit').length,0);
 const b=setup(['']);assert.equal(await publishOne(p,b.rl,{...b.opts,defaults:true}),'skip');assert.equal(b.calls.filter(c=>c.url==='/submit').length,0);
 const c=setup([],{dry:{...validDry,dry_run:false}});await assert.rejects(()=>publishOne(p,c.rl,{...c.opts,defaults:true}));assert.equal(c.calls.filter(c=>c.url==='/submit').length,0);
 const d=setup([],{duplicates:{papers:[{title:p.title}]}});assert.equal(await publishOne(p,d.rl,{...d.opts,defaults:true}),'skip');assert.equal(d.calls.length,1);
});

test('public titles and upload filenames carry no internal identifiers',()=>{
 for(const x of rows){
  const f=payload(x,{title:x.title},{source:Buffer.from('s'),pdf:Buffer.from('%PDF-')});
  assert.equal(f.get('source').name,x.public_name+'.tex');assert.equal(f.get('pdf').name,x.public_name+'.pdf');
  assert.doesNotMatch(x.title+' '+x.public_name.replaceAll('-',' '),/\b(E\d+|M\d+[A-Z]?|S\d{3}|v\d+)\b/i);
 }
});
test('a PDF is accepted only when it matches the pinned SHA-256',()=>{
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'aixiv-')),bytes=Buffer.from('%PDF-example');
 const paper={public_name:'example',pdf:'example.pdf',pdf_sha256:createHash('sha256').update(bytes).digest('hex')};
 try{
  assert.throws(()=>pdfAsset(paper,dir),/Missing/);
  fs.writeFileSync(path.join(dir,'example.pdf'),bytes);assert.deepEqual(pdfAsset(paper,dir),bytes);
  fs.writeFileSync(path.join(dir,'example.pdf'),'%PDF-other');assert.throws(()=>pdfAsset(paper,dir),/differs/);
 }finally{fs.rmSync(dir,{recursive:true});}
});

test('priority sequence has ten public math assets and blocks observed records',async()=>{
 assert.equal(priorityRows().length,10);
 assert.equal(priorityRows()[0].id,'orbital-stability-fourth-order-cubic-quintic');
 for(const [id,record] of [['closed-plane-wave-jet-locus','2612.13864'],['exact-positive-wavenumber-minimum','2612.13862'],['isolated-fourier-shell-no-l2-bound-state','2612.13857']]){
  const item=rows.find(x=>x.id===id),a=setup([]);
  assert.equal(known(item).aixiv_id,record);
  assert.equal(await publishOne(item,a.rl,a.opts),'skip');
  assert.equal(a.calls.length,0);
 }
});
test('overlap review fails closed before any request',async()=>{
 const item=rows.find(x=>x.id==='strict-subadditivity-fourth-order-cubic-quintic'),a=setup(['']);
 assert.equal(await publishOne(item,a.rl,a.opts),'skip');assert.equal(a.calls.length,0);
});
test('editorial cleanup never removes uncertainty',()=>{
 assert.equal(disclosureText('Original model unknown. Confirm original model(s) and roles before publication.'),'Original model unknown.');
 assert.match(disclosureText('No original conversations. The author must review it and add the actual research instructions, decisive ideas, model contributions and failed attempts if known.'),/^No original conversations\.$/);
});
