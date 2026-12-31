#!/usr/bin/env node
// Node.js 20+; no dependencies; uses the documented aiXiv.online v1 API.
// No submission occurs unless the operator enters the exact confirmation phrase AFTER a dry run.
import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {createInterface} from 'node:readline/promises';
import {stdin, stdout} from 'node:process';

const here=path.dirname(fileURLToPath(import.meta.url));
const manifest=JSON.parse(fs.readFileSync(path.join(here,'manifest.json'),'utf8'));
const repo=path.resolve(process.env.MATH_REPO || process.cwd());
const ledgerFile=path.join(here,'receipts.json');
const base='https://aixiv.online/api/v1';
const user=manifest.username;
const aiLevels=['ai-proofread','ai-consulted','ai-assisted','ai-derived','ai-discovered','ai-authored'];
const term='https://aixiv.online/terms';
const token=()=>{
 if(process.env.AIXIV_TOKEN)return process.env.AIXIV_TOKEN;
 const cfg=process.env.AIXIV_CONFIG || path.join(process.platform==='win32'?(process.env.APPDATA||path.join(os.homedir(),'AppData','Roaming')):(process.env.XDG_CONFIG_HOME||path.join(os.homedir(),'.config')),'aixiv','config.json');
 let c={};try{c=JSON.parse(fs.readFileSync(cfg,'utf8'));}catch{}
 if(c.token&&(!c.site||c.site.replace(/\/+$/,'')==='https://aixiv.online'))return c.token;
 throw Error('Run npx aixiv@0.5.0 login first, or set AIXIV_TOKEN from https://aixiv.online/settings. Never paste tokens into this file.');
};
const hash=(bytes)=>createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');
const rows=manifest.papers;
const priority=JSON.parse(fs.readFileSync(path.join(here,'priority-queue.json'),'utf8'));
// Author-reported and publicly observed IDs block duplicate creation; authoritative history wins.
const publishedRecords={...priority.observed_publications,...JSON.parse(fs.readFileSync(path.join(here,'known-publications.json'),'utf8'))};
const priorityRows=()=>priority.topics.flatMap(t=>t.ids.map(get));
const preferredLicense='CC BY-NC-ND 4.0';
const known=p=>publishedRecords[p.id]??null;
const pendingOrPublished=(p,ledger)=>known(p)||ledger[p.id]||null;
const get=(id)=>{const p=rows.find(x=>x.id===id);if(!p)throw Error('Unknown manuscript ID: '+id);return p;};
function readLedger(){if(!fs.existsSync(ledgerFile))return {};return JSON.parse(fs.readFileSync(ledgerFile,'utf8'));}
function writeLedger(ledger){const tmp=ledgerFile+'.tmp';fs.writeFileSync(tmp,JSON.stringify(ledger,null,2)+'\n',{mode:0o600});fs.renameSync(tmp,ledgerFile);}
const sha256=(bytes)=>createHash('sha256').update(bytes).digest('hex');
// The source comes from the pinned commit. The canonical PDF beside it is checked against the pinned SHA-256.
function pdfAsset(p,root=repo){
  const file=path.join(root,p.pdf);
  if(!fs.existsSync(file))throw Error('Missing '+file+'. Set MATH_REPO to an up-to-date clone.');
  const bytes=fs.readFileSync(file);
  if(!bytes.subarray(0,5).equals(Buffer.from('%PDF-')))throw Error('Not a PDF: '+file);
  if(sha256(bytes)!==p.pdf_sha256)throw Error('PDF differs from the validated build: '+file+'. Restore the tracked file with git restore.');
  return bytes;
}
function sourceAsset(rel,sha){
  const bytes=execFileSync('git',['-C',repo,'show',manifest.commit+':'+rel],{maxBuffer:64*1024*1024,stdio:['ignore','pipe','pipe']});
  if(hash(bytes)!==sha)throw Error('Git blob mismatch: '+rel);
  return bytes;
}
function assets(p){return {source:sourceAsset(p.source,p.source_sha),pdf:pdfAsset(p)};}
async function request(endpoint, {method='GET',body,auth=true,json=false}={}){
  const response=await fetch(base+endpoint,{method,body,headers:{...(auth?{Authorization:'Bearer '+token()}:{}),...(json?{'Content-Type':'application/json'}:{})},redirect:'error',signal:AbortSignal.timeout(180000)});
  const raw=await response.text();let data;
  try{data=JSON.parse(raw);}catch{throw Error('Non-JSON aiXiv response: HTTP '+response.status);}
  if(!response.ok || data.ok===false || data.error){
    const code=data.error?.code??response.status;const msg=data.error?.message??'Request failed';
    if(response.status===429)throw Error('Rate limited. Wait at least ten minutes and check your account for a submission before retrying.');
    throw Error('aiXiv '+code+': '+msg+(data.error?.compile_log?'\n'+String(data.error.compile_log).slice(-2500):''));
  }
  return data;
}
function payload(p,fields,a,dry=false){
 const f=new FormData();
 for(const [k,v] of Object.entries(fields)) if(k!=='ai_statement' && v!==null&&v!==undefined && v!=='')f.append(k,String(v));
 f.append('source',new Blob([a.source],{type:'application/x-tex'}),p.public_name+'.tex');
 f.append('pdf',new Blob([a.pdf],{type:'application/pdf'}),p.public_name+'.pdf');
 if(dry)f.append('dry_run','1');
 // No trace/session attachment here, by design.
 return f;
}
// Remove only known editorial instructions, retaining all recorded uncertainty and roles.
function disclosureText(s){return String(s).replace(/The author must review it and add the actual research instructions, decisive ideas, model contributions and failed attempts if known\. ?/g,'').replace(/The author must review it and add the actual research instructions, decisive ideas and model contributions if known\. ?/g,'').replace(/Confirm original model\(s\) and roles before publication\. ?/g,'').trim();}
function metadata(p,level,models,notes,license,category=p.category){
 return {title:p.title,authors:'Richard J. Reyes',abstract:p.abstract,primary_category:category,repo_url:'https://github.com/'+manifest.repo,
  ai_contribution:level,ai_models:models,ai_statement:disclosureText(notes),
  process_summary:disclosureText(p.process_summary)+'\n\nAI/provenance declaration: '+disclosureText(notes),
  verification_notes:p.verification_notes,
  comments:'ORCID: '+p.orcid+'; Affiliation: '+p.affiliation+'. Manuscript date: '+p.manuscript_date+(p.bibliographic_revision?'; Bibliographic revision: '+p.bibliographic_revision:'')+'. Source revision: '+manifest.commit+'. Manuscript: '+p.source+'. Not independently peer-reviewed.',
  license};
}
function list(){
 console.log('Pinned revision:',manifest.commit);
 const ledger=readLedger();
 rows.forEach((p,i)=>console.log(String(i+1).padStart(2),p.id,'|',p.category,'|',pendingOrPublished(p,ledger)?'ALREADY RECORDED':p.hold_reasons.length?'REVIEW FLAGS':p.ai_contribution_proposed?'candidate (quick review)':'candidate (manual AI declaration)','|',p.title));
 console.log('All entries require individual confirmation. Non-primary documents default to hold.');
}
function review(p){console.log(JSON.stringify(p,null,2));console.log('\nSource: https://github.com/'+manifest.repo+'/blob/'+manifest.commit+'/'+p.source+'\nPDF: '+path.join(repo,p.pdf)+' (SHA-256 '+p.pdf_sha256+')');}
const internalId=/\b(?:E\d{1,3}|F\d{2}|M\d{1,2}[A-Z]?|S\d{3}|GC\d{1,3}|v\d+)\b/i;
function validatePriority(){
 if(priority.topics.length!==9||priority.topics.some((t,i)=>t.rank!==i+1||!Array.isArray(t.ids)))throw Error('Invalid priority ranks');
 const ids=priority.topics.flatMap(t=>t.ids);
 if(new Set(ids).size!==ids.length||ids.some(id=>!rows.some(p=>p.id===id)))throw Error('Invalid priority manuscript IDs');
 if(known(get('closed-plane-wave-jet-locus'))?.aixiv_id!=='2612.13864')throw Error('Missing revision-only guard');
}
function priorityList(){
 const ledger=readLedger();
 for(const t of priority.topics){console.log(t.rank+'. '+t.topic+' | '+t.note);for(const id of t.ids){const p=get(id),record=pendingOrPublished(p,ledger);console.log('  '+id+' | '+(record?'RECORDED / REVISION ONLY '+(record.aixiv_id??''):p.hold_reasons.length?'HOLD':quickFields(p)?'READY FOR REVIEW':'MANUAL AI DECLARATION'));}}
}
function validateManifest(){
 validatePriority();
 if(!rows.length||new Set(rows.map(p=>p.id)).size!==rows.length||new Set(rows.map(p=>p.public_name)).size!==rows.length)throw Error('Unexpected manuscript inventory.');
 for(const p of rows){
  if(!p.title||!p.previous_title||!p.public_name||!p.abstract||!p.source||!p.pdf||!p.category||p.authors!=='Richard J. Reyes'||p.orcid!=='0009-0005-5975-8718'||!p.source_author.startsWith('Richard J. Reyes')||!Array.isArray(p.hold_reasons)||!Array.isArray(p.models))throw Error('Invalid metadata: '+p.id);
  if(!/^[0-9a-f]{40}$/.test(p.source_sha)||!/^[0-9a-f]{64}$/.test(p.pdf_sha256))throw Error('Invalid pinned SHA: '+p.id);
  if(internalId.test(p.title)||internalId.test(p.public_name.replaceAll('-',' ')))throw Error('Internal identifier in public title or filename: '+p.id);
  if(!/^\d{4}-\d{2}-\d{2}$/.test(p.manuscript_date)||!p.manuscript_date_basis||!Number.isInteger(p.reference_count)||p.reference_count<1)throw Error('Invalid manuscript date/reference metadata: '+p.id);
 }
}
async function selftest(){
 validateManifest();
 const p=rows[0], source=Buffer.from('test source'),pdf=Buffer.from('%PDF-test');
 const f=payload(p,metadata(p,'ai-assisted','Claude Opus 5.5','test declaration','CC BY 4.0'),{source,pdf});
 if(f.get('authors')!=='Richard J. Reyes'||f.get('primary_category')!==p.category||f.has('trace')||f.has('anonymous'))throw Error('Payload self-test failed.');
 if(Buffer.compare(Buffer.from(await f.get('source').arrayBuffer()),source)||Buffer.compare(Buffer.from(await f.get('pdf').arrayBuffer()),pdf))throw Error('Asset byte check failed.');
 if(hash(Buffer.from('hello\n'))!=='ce013625030ba8dba906f756967f9e9ca394464a')throw Error('Git hash check failed.');
 console.log('PASS: '+rows.length+' unique entries, author/ORCID/date/reference/hash format, multipart fields, exact byte preservation, no sessions, Git blob hashing. No network or publication.');
}
async function preflight(rl){
 const account=await request('/me');const a=account.user??account.account??account.me??account;
 const canSubmit=account.can_submit??a.can_submit;
 if(canSubmit!==true)throw Error('Account not confirmed eligible to submit. Verify your account at https://aixiv.online/settings and check the /me result.');
 const username=a.username??account.username??null;
 if(!username)throw Error('API did not identify the account username; stop.');
 if(username.toLowerCase()!==user.toLowerCase())throw Error('Authenticated username mismatch: expected '+user);
 console.log('Authenticated eligible account:',username??'(username not provided by API)');
 if((await rl.question('Confirm this is your Richard J. Reyes / rickyjreyes account [type rickyjreyes]: ')).trim()!==user)throw Error('Account not approved.');
}
const norm=s=>String(s??'').toLowerCase().normalize('NFKD').replace(/[^\p{L}\p{N}]+/gu,'');
function possibleDuplicates(result,title){
 const seen=[];function visit(x){if(!x||typeof x!=='object')return;if(Array.isArray(x)){x.forEach(visit);return;}if(typeof x.title==='string'&&norm(x.title)===norm(title))seen.push({title:x.title,id:x.aixiv_id??x.id,url:x.abs_url??x.url});Object.values(x).forEach(visit);}visit(result);return seen;
}
function quickFields(p){
 if(!p.ai_contribution_proposed||!aiLevels.includes(p.ai_contribution_proposed)||p.hold_reasons.length||p.kind!=='primary')return null;
 return metadata(p,p.ai_contribution_proposed,p.models.join(', '),p.ai_statement,preferredLicense);
}
function validateDry(dry,fields){
 if(dry.ok!==true||dry.dry_run!==true||!dry.resolved)throw Error('Server did not confirm successful dry-run validation.');
 for(const k of ['title','authors','abstract']){
  if(typeof dry.resolved[k]!=='string'||dry.resolved[k].trim().replace(/\s+/g,' ')!==String(fields[k]).trim().replace(/\s+/g,' '))throw Error('Dry run missing or changed '+k+'; stop and inspect.');
 }
 for(const k of ['license','primary_category','ai_contribution']){
  const v=dry.resolved[k]??dry[k];
  if(v!=null&&v!==fields[k])throw Error('Server changed '+k+'; stop and inspect.');
 }
 if(Array.isArray(dry.sessions_would_attach)&&dry.sessions_would_attach.length)throw Error('Unexpected session attachment; stop.');
 return (dry.resolved.license??dry.license)!=null;
}
async function detailedFields(p,rl){
 console.log('\n--- REVIEW ---');review(p);
 const category=(await rl.question('Primary category ['+p.category+']: ')).trim()||p.category;
 const level=(await rl.question('AI level ('+aiLevels.join(' | ')+')'+(p.ai_contribution_proposed?' [suggested '+p.ai_contribution_proposed+']':' [required; original model not established]')+': ')).trim();
 if(!aiLevels.includes(level)){console.log('An explicit valid AI level is required; skipped.');return null;}
 const models=(await rl.question('Confirmed AI models and roles (edit or accept suggested list) ['+p.models.join(', ')+']: ')).trim()||p.models.join(', ');
 const extra=(await rl.question('Enter source-backed corrections/additions to the research process and AI contribution, or type CONFIRM if the displayed disclosure is accurate: ')).trim();
 if(!extra||(!p.ai_contribution_proposed&&extra==='CONFIRM')){console.log('Skipped: provide a manuscript-specific author declaration, including any genuinely unknown original model or role.');return null;}
 const notes=p.ai_statement+(extra==='CONFIRM'?'':'\nAuthor clarification: '+extra);
 console.log('License terms:',term,'\nPermanent public record; withdrawal does not erase previous versions.');
 const license=(await rl.question('Type the exact license to authorize (e.g. CC BY 4.0), or leave blank to skip: ')).trim();
 if(!license)return null;

 return metadata(p,level,models,notes,license,category);
}
async function publishOne(p,rl,{batch=false,quick=false,defaults=false,requestFn=request,assetsFn=assets,readLedgerFn=readLedger,writeLedgerFn=writeLedger,now=Date.now}={}){
 const ledger=readLedgerFn();
 if(pendingOrPublished(p,ledger)){console.log('Known publication or receipt; skipping:',p.id,pendingOrPublished(p,ledger));return 'skip';}
 if(defaults&&!quickFields(p)){console.log('HOLD or manual AI declaration required:',p.id);return 'skip';}
 const recent=[...Object.values(ledger),...Object.values(publishedRecords)].find(x=>x.status==='published'&&now()-Date.parse(x.finished_at)<600000);
 if(recent)throw Error('A paper was published within the last ten minutes. Wait before submitting another.');
 
 if(p.hold_reasons.length){console.log('\nREVIEW FLAGS:',p.hold_reasons.join('\n- '));
  if(batch){console.log('Skipped in batch; run publish '+p.id+' individually after reconciliation.');return 'skip';}
  if(!p.source_author.includes('Richard J. Reyes')){console.log('Blocked: existing PDF author field differs. Correct the manuscript, regenerate PDF and refresh manifest hashes before submission.');return 'skip';}
  if((await rl.question('After resolving flags, type REVIEWED '+p.id+': ')).trim()!=='REVIEWED '+p.id)return 'skip';
 }
 const a=assetsFn(p);
 if(priority.topics.some(t=>t.rank===3&&t.ids.includes(p.id))){
  console.log('Overlap review: strict binding and minimizer existence already underlie aiXiv:2612.13233. Confirm the standalone contribution and prior publication status before sending.');
  if((await rl.question('Type DISTINCT '+p.id+' only if reconciled: ')).trim()!=='DISTINCT '+p.id)return 'skip';
 }
 // Titles were corrected after some papers were published, so look for the earlier title as well.
 let found=[];
 for(const title of new Set([p.title,p.previous_title])){
  found=possibleDuplicates(await requestFn('/papers?q='+encodeURIComponent(title)+'&limit=20',{auth:false}),title);
  if(found.length)break;
 }
 if(found.length){console.log('Possible exact duplicate(s):',JSON.stringify(found,null,2));console.log('Do not publish a duplicate; check ownership and use the revision workflow if needed.');return 'skip';}
 console.log('No exact title match detected. Search results are not exhaustive; manually review your account papers before each publication.');
 let fields=quick||defaults?quickFields(p):null;
 if(defaults){
  // This explicit command authorizes validation of public Git artifacts, not publication.
  // Preserve recorded provenance without implying a separate detailed author review.
  fields.process_summary=disclosureText(p.process_summary)+'\n\nRecorded AI/provenance declaration: '+fields.ai_statement;
  console.log('\nUsing established settings:',p.id,'\nAuthor:',fields.authors,'\nORCID:',p.orcid,'\nCategory:',fields.primary_category,'\nAI level:',fields.ai_contribution,'\nAI models:',fields.ai_models,'\nLicense:',fields.license);
  console.log('Full metadata: node submit.mjs review '+p.id);
  console.log('PDF and source SHA verified:',p.pdf_sha256,p.source_sha);
  console.log('Sending public source and PDF for validation only; no publication or private session attachment.');
 } else if(fields){
  console.log('\n--- PREPARED METADATA: review every field ---');
  console.log(JSON.stringify(fields,null,2));
  console.log('Source:', 'https://github.com/'+manifest.repo+'/blob/'+manifest.commit+'/'+p.source);
  console.log('PDF:', path.join(repo,p.pdf));
  console.log('License terms:',term,'\nConfirm no broader prior grant conflicts, you have publication rights, and the process/AI statement accurately describes your research. No private sessions. Check your account papers for duplicates.');
  console.log('PDF and source SHA verified:',p.pdf_sha256,p.source_sha);
  const choice=(await rl.question('Approve these exact fields and send for validation only [DRY RUN / EDIT / Enter to skip]: ')).trim();
  if(choice==='EDIT')fields=null;
  else if(choice!=='DRY RUN')return 'skip';
 } 
 if(!fields){
  fields=await detailedFields(p,rl);
  if(!fields)return 'skip';
  console.log('\nEXACT SUBMISSION METADATA:\n'+JSON.stringify(fields,null,2));
  console.log('PDF and source SHA verified:',p.pdf_sha256,p.source_sha);
  if((await rl.question('Authorize sending these public artifacts to aiXiv for validation only? Type DRY RUN: ')).trim()!=='DRY RUN')return 'skip';
 }
 const dry=await requestFn('/submit?dry_run=1',{method:'POST',body:payload(p,fields,a,true)});
 const licenseEchoed=validateDry(dry,fields);
 if(defaults){
  console.log('DRY RUN PASSED:',dry.resolved.title,'|',dry.resolved.authors);
  if(dry.warnings)console.log('Server warnings:',JSON.stringify(dry.warnings,null,2));
  console.log('License terms:',term,'\nConfirm publication rights, prior grants and accuracy of manuscript-specific AI attribution before publishing.');
 }else console.log('DRY-RUN RESPONSE (review resolved metadata, warnings and license):\n'+JSON.stringify(dry,null,2));
 if(!licenseEchoed)console.warn('Server did not echo license. Requested '+fields.license+'; final approval acknowledges that the license is not yet independently confirmed. Check the public record after publication.');
 const approval=(await rl.question('To publish this specific paper permanently, type PUBLISH '+p.id+(defaults?' [or quit / Enter to skip]':'')+': ')).trim();
 if(approval!=='PUBLISH '+p.id){console.log('Not published.');return defaults&&approval.toLowerCase()==='quit'?'quit':'skip';}
 // Store pending before the POST. A dropped connection can mask a successful submission.
 // Never automatically retry ambiguous publication; inspect your account and reconcile first.
 ledger[p.id]={status:'pending',title:p.title,started_at:new Date().toISOString(),source_sha:p.source_sha,pdf_sha256:p.pdf_sha256};writeLedgerFn(ledger);
 try{
  const data=await requestFn('/submit',{method:'POST',body:payload(p,fields,a)});
  const id=data.aixiv_id??data.paper?.aixiv_id;
  const url=data.abs_url??data.paper?.abs_url;
  if(!id&&!url)throw Error('Publication response lacks ID/URL. Inspect account before retrying.');
  ledger[p.id]={...ledger[p.id],status:'published',aixiv_id:id??null,abs_url:url??null,finished_at:new Date().toISOString()};writeLedgerFn(ledger);
  console.log('Publication receipt:',JSON.stringify(ledger[p.id],null,2));
  if(id){try{await requestFn('/papers/'+encodeURIComponent(id),{method:'PATCH',json:true,body:JSON.stringify({ai_statement:fields.ai_statement})});console.log('AI-use statement saved.');}catch(e){console.warn('Paper published; separate AI-use statement not saved. The process summary still contains the disclosure. Use the Edit page to add it. '+e.message);}}
  if(id){try{
   const record=await requestFn('/papers/'+encodeURIComponent(id));
   const reported=record.paper?.license??record.license??record.paper?.metadata?.license??record.metadata?.license;
   if(reported===fields.license)console.log('Published license verified:',reported);
   else console.warn('Published license not verified or differs:',reported??'(not returned)','Requested:',fields.license,'Check the paper page; do not republish.');
  }catch(e){console.warn('Unable to verify published license; inspect the public page. '+e.message);}}
  return 'published';
 }catch(e){console.error('Publication result uncertain; pending receipt retained. Check aiXiv account before retrying.');throw e;}
}
async function main(){
 validateManifest();const [cmd='list',id]=process.argv.slice(2);
 if(cmd==='list')return list();
 if(cmd==='priority-list')return priorityList();
 if(cmd==='priority-check'){for(const p of priorityRows()){assets(p);console.log('VERIFIED',p.id);}return;}
 if(cmd==='review')return review(get(id));
 if(cmd==='self-test')return selftest();
 if(cmd==='check'){for(const p of rows){assets(p);console.log('VERIFIED',p.id);}return;}
 if(!['publish','batch','publish-quick','batch-quick','publish-defaults','batch-defaults','batch-priority'].includes(cmd))throw Error('Usage: node submit.mjs list | review ID | check | self-test | publish ID | batch | publish-quick ID | batch-quick | publish-defaults ID | batch-defaults | priority-list | priority-check | batch-priority');
 if(!stdin.isTTY||!stdout.isTTY)throw Error('Publishing requires an interactive terminal.');
 const rl=createInterface({input:stdin,output:stdout});
 try {
   await preflight(rl);
   if(cmd==='publish'||cmd==='publish-quick'||cmd==='publish-defaults')await publishOne(get(id),rl,{quick:cmd==='publish-quick',defaults:cmd==='publish-defaults'});
   else {
    for(const p of (cmd==='batch-priority'?priorityRows():rows)){
      if(pendingOrPublished(p,readLedger())){console.log('ALREADY RECORDED',p.id);continue;}
      if(p.kind!=='primary'||p.hold_reasons.length){console.log('HOLD',p.id);continue;}
      if(cmd==='batch-priority'){
       // Priority never auto-selects unknown AI provenance. The detailed path requires explicit declaration.
      }else if(cmd==='batch-defaults'){
       if(!quickFields(p)){console.log('MANUAL AI DECLARATION REQUIRED',p.id);continue;}
      }else{
       const choice=(await rl.question('Review '+p.id+'? [y/N/quit] ')).trim().toLowerCase();if(choice==='quit')break;if(choice!=='y')continue;
      }
      const outcome=await publishOne(p,rl,{batch:true,quick:cmd==='batch-quick'||cmd==='batch-priority',defaults:cmd==='batch-defaults'});
      if(outcome==='quit')break;
      if(outcome==='published'){console.log('Stopping after one successful publication to respect rate limits. Wait at least ten minutes, then rerun batch; receipts prevent repeat publication.');break;}
    }
   }
 } finally {rl.close();}
}
export { pdfAsset, payload, quickFields, validateDry, possibleDuplicates, publishOne, rows, known, priorityRows, priorityList, disclosureText };
if(process.argv[1]&&path.resolve(process.argv[1])===fileURLToPath(import.meta.url))main().catch(e=>{console.error(e.message);process.exitCode=1;});

