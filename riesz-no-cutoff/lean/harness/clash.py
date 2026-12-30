# clash.py : public declarations with equal full names in different tracked modules (run in the lean directory)
import re,subprocess,collections
fs=subprocess.run(['git','ls-files','RieszChaos'],capture_output=True,text=True).stdout.split()
D=collections.defaultdict(set)
kw=re.compile(r'^(?:@\[[^\]]*\]\s*)?((?:private|protected|noncomputable|public)\s+)*(theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([^\s:({\[⦃]+)')
for f in fs:
    if not f.endswith('.lean'): continue
    ns=[];com=0
    for l in open(f):
        if '/-' in l and '-/' not in l: com=1
        if com:
            if '-/' in l: com=0
            continue
        m=re.match(r'^(namespace|section|end)\b\s*(\S*)',l)
        if l.startswith('@[expose] public section') or l.startswith('public section'): continue
        if m:
            k,n=m.groups()
            if k=='namespace': ns.append(('n',n))
            elif k=='section': ns.append(('s',n))
            elif ns: ns.pop()
            continue
        m=kw.match(l)
        if m and not l.startswith('private') and 'private ' not in l.split(m.group(2))[0]:
            n=m.group(3)
            full=n[7:] if n.startswith('_root_.') else '.'.join([x for t,x in ns if t=='n']+[n])
            D[full].add(f)
for n,s in sorted(D.items()):
    if len(s)>1: print(n,*sorted(s))
