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
const get=(id)=>{const p=rows.find(x=>x.id===id);if(!p)throw Error('Unknown manuscript ID: '+id);return p;};
function readLedger(){if(!fs.existsSync(ledgerFile))return {};return JSON.parse(fs.readFileSync(ledgerFile,'utf8'));}
function writeLedger(ledger){const tmp=ledgerFile+'.tmp';fs.writeFileSync(tmp,JSON.stringify(ledger,null,2)+'\n',{mode:0o600});fs.renameSync(tmp,ledgerFile);}
function asset(rel,sha){
  const bytes=execFileSync('git',['-C',repo,'show',manifest.commit+':'+rel],{maxBuffer:64*1024*1024,stdio:['ignore','pipe','pipe']});
  if(hash(bytes)!==sha)throw Error('Git blob mismatch: '+rel);
  if(rel.endsWith('.pdf')&&!bytes.subarray(0,5).equals(Buffer.from('%PDF-')))throw Error('Not a PDF: '+rel);
  return bytes;
}
function assets(p){return {source:asset(p.source,p.source_sha),pdf:asset(p.pdf,p.pdf_sha)};}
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
 f.append('source',new Blob([a.source],{type:'application/x-tex'}),path.basename(p.source));
 f.append('pdf',new Blob([a.pdf],{type:'application/pdf'}),path.basename(p.pdf));
 if(dry)f.append('dry_run','1');
 // No trace/session attachment here, by design.
 return f;
}
function metadata(p,level,models,notes,license,category=p.category){
 return {title:p.title,authors:'Richard J. Reyes',abstract:p.abstract,primary_category:category,repo_url:'https://github.com/'+manifest.repo,
  ai_contribution:level,ai_models:models,ai_statement:notes,
  process_summary:p.process_summary+'\n\nAuthor-reviewed declaration: '+notes,
  verification_notes:p.verification_notes,
  comments:'ORCID: '+p.orcid+'; Affiliation: '+p.affiliation+'. Source revision: '+manifest.commit+'. Manuscript: '+p.source+'. Not independently peer-reviewed.',
  license};
}
function list(){
 console.log('Pinned revision:',manifest.commit);
 rows.forEach((p,i)=>console.log(String(i+1).padStart(2),p.id,'|',p.category,'|',p.hold_reasons.length?'REVIEW FLAGS':'candidate','|',p.title));
 console.log('All entries require individual confirmation. Non-primary documents default to hold.');
}
function review(p){console.log(JSON.stringify(p,null,2));console.log('\nSource: https://github.com/'+manifest.repo+'/blob/'+manifest.commit+'/'+p.source+'\nPDF: https://github.com/'+manifest.repo+'/blob/'+manifest.commit+'/'+p.pdf);}
function validateManifest(){
 if(rows.length!==30||new Set(rows.map(p=>p.id)).size!==30)throw Error('Unexpected manuscript inventory.');
 for(const p of rows){
  if(!p.title||!p.abstract||!p.source||!p.pdf||!p.category||p.authors!=='Richard J. Reyes'||p.orcid!=='0009-0005-5975-8718')throw Error('Invalid metadata: '+p.id);
  if(!/^[0-9a-f]{40}$/.test(p.source_sha)||!/^[0-9a-f]{40}$/.test(p.pdf_sha))throw Error('Invalid pinned SHA: '+p.id);
 }
}
async function selftest(){
 validateManifest();
 const p=rows[0], source=Buffer.from('test source'),pdf=Buffer.from('%PDF-test');
 const f=payload(p,metadata(p,'ai-assisted','Claude Opus 5.5','test declaration','CC BY 4.0'),{source,pdf});
 if(f.get('authors')!=='Richard J. Reyes'||f.get('primary_category')!==p.category||f.has('trace')||f.has('anonymous'))throw Error('Payload self-test failed.');
 if(Buffer.compare(Buffer.from(await f.get('source').arrayBuffer()),source)||Buffer.compare(Buffer.from(await f.get('pdf').arrayBuffer()),pdf))throw Error('Asset byte check failed.');
 if(hash(Buffer.from('hello\n'))!=='ce013625030ba8dba906f756967f9e9ca394464a')throw Error('Git hash check failed.');
 console.log('PASS: 30 unique entries, author/ORCID/hash format, multipart fields, exact byte preservation, no sessions, Git blob hashing. No network or publication.');
}
async function preflight(rl){
 const account=await request('/me');const a=account.user??account.account??account.me??account;
 const canSubmit=account.can_submit??a.can_submit;
 if(canSubmit!==true)throw Error('Account not confirmed eligible to submit. Verify your account at https://aixiv.online/settings and check the /me result.');
 const username=a.username??account.username??null;
 if(username&&username.toLowerCase()!==user.toLowerCase())throw Error('Authenticated username mismatch: expected '+user);
 console.log('Authenticated eligible account:',username??'(username not provided by API)');
 if((await rl.question('Confirm this is your Richard J. Reyes / rickyjreyes account [type rickyjreyes]: ')).trim()!==user)throw Error('Account not approved.');
}
const norm=s=>String(s??'').toLowerCase().normalize('NFKD').replace(/[^\p{L}\p{N}]+/gu,'');
function possibleDuplicates(result,title){
 const seen=[];function visit(x){if(!x||typeof x!=='object')return;if(Array.isArray(x)){x.forEach(visit);return;}if(typeof x.title==='string'&&norm(x.title)===norm(title))seen.push({title:x.title,id:x.aixiv_id??x.id,url:x.abs_url??x.url});Object.values(x).forEach(visit);}visit(result);return seen;
}
async function publishOne(p,rl,{batch=false}={}){
 const ledger=readLedger();
 const recent=Object.values(ledger).find(x=>x.status==='published'&&Date.now()-Date.parse(x.finished_at)<600000);
 if(recent)throw Error('A paper was published within the last ten minutes. Wait before submitting another.');
 if(ledger[p.id]){console.log('Receipt exists; skipping pending or published item:',p.id,ledger[p.id]);return 'skip';}
 if(p.hold_reasons.length){console.log('\nREVIEW FLAGS:',p.hold_reasons.join('\n- '));
  if(batch){console.log('Skipped in batch; run publish '+p.id+' individually after reconciliation.');return 'skip';}
  if(!p.source_author.includes('Richard J. Reyes')){console.log('Blocked: existing PDF author field differs. Correct the manuscript, regenerate PDF and refresh manifest hashes before submission.');return 'skip';}
  if((await rl.question('After resolving flags, type REVIEWED '+p.id+': ')).trim()!=='REVIEWED '+p.id)return 'skip';
 }
 const a=assets(p);
 console.log('\n--- REVIEW ---');review(p);
 const duplicates=await request('/papers?q='+encodeURIComponent(p.title)+'&limit=20',{auth:false});
 const found=possibleDuplicates(duplicates,p.title);
 if(found.length){console.log('Possible exact duplicate(s):',JSON.stringify(found,null,2));console.log('Do not publish a duplicate; check ownership and use the revision workflow if needed.');return 'skip';}
 console.log('No exact title match detected. Search results are not exhaustive; manually review your account papers before each publication.');
 const category=(await rl.question('Primary category ['+p.category+']: ')).trim()||p.category;
 const level=(await rl.question('AI level ('+aiLevels.join(' | ')+')'+(p.ai_contribution_proposed?' [suggested '+p.ai_contribution_proposed+']':' [required; original model not established]')+': ')).trim();
 if(!aiLevels.includes(level)){console.log('An explicit valid AI level is required; skipped.');return 'skip';}
 const models=(await rl.question('Confirmed AI models and roles (edit or accept suggested list) ['+p.models.join(', ')+']: ')).trim()||p.models.join(', ');
 const extra=(await rl.question('Enter source-backed corrections/additions to the research process and AI contribution, or type CONFIRM if the displayed disclosure is accurate: ')).trim();
 if(!extra){console.log('Skipped: AI contribution not approved.');return 'skip';}
 const notes=p.ai_statement+(extra==='CONFIRM'?'':'\nAuthor clarification: '+extra);
 console.log('License terms:',term,'\nPermanent public record; withdrawal does not erase previous versions.');
 const license=(await rl.question('Type the exact license to authorize (e.g. CC BY 4.0), or leave blank to skip: ')).trim();
 if(!license)return 'skip';
 const fields=metadata(p,level,models,notes,license,category);
 console.log('\nEXACT SUBMISSION METADATA:\n'+JSON.stringify(fields,null,2));
 console.log('PDF and source SHA verified:',p.pdf_sha,p.source_sha);
 if((await rl.question('Authorize sending these public artifacts to aiXiv for validation only? Type DRY RUN: ')).trim()!=='DRY RUN')return 'skip';
 const dry=await request('/submit?dry_run=1',{method:'POST',body:payload(p,fields,a,true)});
 if(dry.resolved?.authors && norm(dry.resolved.authors)!==norm(fields.authors))throw Error('Server resolved a different author; stop and inspect.');
 console.log('DRY-RUN RESPONSE (review resolved metadata, warnings and license):\n'+JSON.stringify(dry,null,2));
 if((await rl.question('To publish this specific paper permanently, type PUBLISH '+p.id+': ')).trim()!=='PUBLISH '+p.id){console.log('Not published.');return 'skip';}
 // Store pending before the POST. A dropped connection can mask a successful submission.
 // Never automatically retry ambiguous publication; inspect your account and reconcile first.
 ledger[p.id]={status:'pending',title:p.title,started_at:new Date().toISOString(),source_sha:p.source_sha,pdf_sha:p.pdf_sha};writeLedger(ledger);
 try{
  const data=await request('/submit',{method:'POST',body:payload(p,fields,a)});
  const id=data.aixiv_id??data.paper?.aixiv_id;
  const url=data.abs_url??data.paper?.abs_url;
  if(!id&&!url)throw Error('Publication response lacks ID/URL. Inspect account before retrying.');
  ledger[p.id]={...ledger[p.id],status:'published',aixiv_id:id??null,abs_url:url??null,finished_at:new Date().toISOString()};writeLedger(ledger);
  console.log('Publication receipt:',JSON.stringify(ledger[p.id],null,2));
  if(id){try{await request('/papers/'+encodeURIComponent(id),{method:'PATCH',json:true,body:JSON.stringify({ai_statement:fields.ai_statement})});console.log('AI-use statement saved.');}catch(e){console.warn('Paper published; separate AI-use statement not saved. The process summary still contains the disclosure. Use the Edit page to add it. '+e.message);}}
  return 'published';
 }catch(e){console.error('Publication result uncertain; pending receipt retained. Check aiXiv account before retrying.');throw e;}
}
async function main(){
 validateManifest();const [cmd='list',id]=process.argv.slice(2);
 if(cmd==='list')return list();
 if(cmd==='review')return review(get(id));
 if(cmd==='self-test')return selftest();
 if(cmd==='check'){for(const p of rows){assets(p);console.log('VERIFIED',p.id);}return;}
 if(!['publish','batch'].includes(cmd))throw Error('Usage: node submit.mjs list | review ID | check | self-test | publish ID | batch');
 if(!stdin.isTTY||!stdout.isTTY)throw Error('Publishing requires an interactive terminal.');
 const rl=createInterface({input:stdin,output:stdout});
 try {
   await preflight(rl);
   if(cmd==='publish')await publishOne(get(id),rl);
   else {
    for(const p of rows){
      if(p.kind!=='primary'||p.hold_reasons.length){console.log('HOLD',p.id);continue;}
      const choice=(await rl.question('Review '+p.id+'? [y/N/quit] ')).trim().toLowerCase();if(choice==='quit')break;if(choice!=='y')continue;
      const outcome=await publishOne(p,rl,{batch:true});
      if(outcome==='published'){console.log('Stopping after one successful publication to respect rate limits. Wait at least ten minutes, then rerun batch; receipts prevent repeat publication.');break;}
    }
   }
 } finally {rl.close();}
}
main().catch(e=>{console.error(e.message);process.exitCode=1;});
