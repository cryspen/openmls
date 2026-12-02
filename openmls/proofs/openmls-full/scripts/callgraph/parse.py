import re, sys, json, collections, os
# proofs/openmls-full/, two levels above this script
P=os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), '')
files={'funs':P+'lean/OpenmlsFull/Extraction/Funs.lean',
 'ext':P+'Assumptions/FunsExternal.lean','deps':P+'Assumptions/Deps.lean',
 'msm':P+'Assumptions/MissingStdModels.lean','dm':P+'Assumptions/DepsModels.lean'}
decls={}  # name -> dict(kind, file, body, src, attrs)
start=re.compile(r'^(?:(@\[[^\]]*\]\s*)*)(def|opaque|axiom|theorem|impl_def|partial_fixpoint|instance|abbrev|structure)\b\s*(\S*)')
for k,f in files.items():
    lines=open(f).read().split('\n')
    cur=None; doc=''; attrs=''
    for i,l in enumerate(lines):
        if l.startswith('/--'): doc=l; 
        if l.startswith('@['): attrs+=l
        m=start.match(l)
        if m and m.group(2)!='partial_fixpoint':
            name=m.group(3)
            if not name or name.startswith('{') or name.startswith('('):
                # name on next line
                name=lines[i+1].strip().split()[0]
            src=''
            # look back for Source
            for j in range(max(0,i-6),i):
                if 'Source:' in lines[j]: src=lines[j].split('Source:')[1].strip()
            cur={'kind':k+':'+m.group(2),'line':i+1,'body':[],'src':src,'attrs':attrs+(m.group(1) or ''),'stub':False}
            decls.setdefault(name,cur) if k!='funs' else decls.__setitem__(name,cur)
            attrs=''
        elif cur is not None:
            if l and not l[0].isspace() and not l.startswith('|') and not l.startswith('partial_fixpoint'):
                if l.startswith('/-') or l.startswith('@[') or l.startswith('end') or l.startswith('namespace'): pass
            cur['body'].append(l)
        if cur is not None and 'Stub.stub' in l: cur['stub']=True
json.dump({n:{'kind':d['kind'],'line':d['line'],'src':d['src'],'stub':d['stub'],'attrs':d['attrs'],'body':'\n'.join(d['body'])} for n,d in decls.items()},open('decls.json','w'))
print(len(decls), collections.Counter(d['kind'] for d in decls.values()))
