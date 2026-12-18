"""Compare theorem statements (cut at their own depth-0 `:=`, skipping let/have/set) and full definition bodies of Lean files against a git revision.
usage (from the lean/ directory): python3 harness/scripts/stmtcmp.py [--rev REV] files..."""
import re,subprocess,sys
args=sys.argv[1:]
rev='HEAD'
if args and args[0]=='--rev': rev=args[1]; args=args[2:]
STOP=re.compile(r'^(/--|/-!|theorem |lemma |def |noncomputable |abbrev |structure |class |instance |inductive |end\b|namespace |section\b|open |@\[|variable|private |protected |set_option |attribute |#|public |module\b|import )',re.M)
HEAD_RE=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+)*(theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+(\S+)',re.M)
def norm(t):
    t=re.sub(r'--[^\n]*','',t)
    t=re.sub(r'/-.*?-/','',t,flags=re.S)
    return ' '.join(t.split())
def cut(body):
    depth=0; pending=0; i=0; n=len(body)
    while i<n:
        ch=body[i]
        if ch in '([{⟨': depth+=1
        elif ch in ')]}⟩': depth-=1
        elif depth==0 and re.match(r'(?<![\w.])(let|have|set)\s',body[i:i+5]) and (i==0 or not (body[i-1].isalnum() or body[i-1] in '_.')):
            pending+=1
        elif depth==0 and body.startswith(':=',i):
            if pending>0: pending-=1
            else: return body[:i]
            i+=2; continue
        i+=1
    return body
def items(src):
    out={}
    for m in HEAD_RE.finditer(src):
        kind,name=m.group(1),m.group(2)
        nxt=STOP.search(src,m.end())
        body=src[m.start():nxt.start() if nxt else len(src)]
        body=re.sub(r'--[^\n]*','',body); body=re.sub(r'/-.*?-/','',body,flags=re.S)
        if kind in('theorem','lemma','instance'):
            body=cut(body)
        out[name]=norm(body)
    return out
for f in args:
    old=subprocess.run(['git','show',f'{rev}:coulomb-cutoff-below-sqrtN/lean/'+f],capture_output=True,text=True).stdout
    try: new=open(f).read()
    except FileNotFoundError: print(f,'FILE GONE'); continue
    so,sn=items(old),items(new)
    for k,v in so.items():
        if k not in sn: print(f,'MISSING',k)
        elif sn[k]!=v:
            print(f,'CHANGED',k)
            i=next((j for j in range(min(len(v),len(sn[k]))) if v[j]!=sn[k][j]),min(len(v),len(sn[k])))
            print('  old:',v[max(0,i-80):i+200]); print('  new:',sn[k][max(0,i-80):i+200])
print('done')
