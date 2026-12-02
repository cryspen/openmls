import json,re,sys,collections
d=json.load(open('decls.json'))
tok=re.compile(r"[A-Za-z_][A-Za-z0-9_'!]*(?:\.[A-Za-z_][A-Za-z0-9_'!]*)+")
SKIP=re.compile(r'^(log\.|core\.fmt\.)|CoreFmtDebug|CoreFmtDisplay|Serde|CoreErrorError|Insts\.CoreHash|thiserror')
def refs(n):
    b=d[n]['body']
    return set(t for t in tok.findall(b) if t in d and t!=n)
def reach(roots, stop=()):
    seen=set(); st=list(roots); skipped=set()
    while st:
        n=st.pop()
        if n in seen: continue
        seen.add(n)
        if any(n.startswith(s) for s in stop) and n not in roots: continue
        for r in refs(n):
            if SKIP.search(r): skipped.add(r); continue
            st.append(r)
    return seen, skipped
def stats(seen):
    c=collections.Counter(); loc=0; files=collections.Counter()
    out=collections.defaultdict(list)
    for n in seen:
        k=d[n]['kind']; b=d[n]['body']
        c[k]+=1
        if k.startswith('funs'):
            if '[rust_loop]' in d[n]['attrs']: c['loops']+=1
            if '.closure' in n and 'call' in n.split('.')[-1]: c['closure_impls']+=1
            loc+=b.count('\n')
            m=re.search(r"'openmls/src/([^']+)'",d[n]['src'])
            if m: files[m.group(1)]+=1
            c['massert']+=b.count('massert')
            c['fail_panic']+=b.count('fail panic')
            c['arith']+=len(re.findall(r'← [^\n]*?[a-zA-Z0-9_)] (\+|-|\*|/|%) [a-zA-Z0-9_(]',b))
            c['index']+=len(re.findall(r'index_usize|\.index\b|index_mut|Slice\.get\b|unwrap|expect',b))
            c['hashmap']+=len(re.findall(r'hash\.map\.HashMap',b)); c['hashset']+=len(re.findall(r'hash\.set\.HashSet',b)); c['btree']+=len(re.findall(r'BTreeMap|BTreeSet',b))
            c['crypto_calls']+=len(re.findall(r'OpenMlsCryptoInst\.\w+|OpenMlsCrypto\.\w+',b))
            c['tls_ser']+=len(re.findall(r'tls_serialize|tls_deserialize|tls_serialized_len',b))
        if d[n]['stub'] or k.endswith('opaque') or k.endswith('axiom'): out['opaque'].append(n)
    c['lines']=loc
    return c, files, out
if __name__=='__main__':
    roots=sys.argv[1].split(',')
    stop=tuple(sys.argv[2].split(',')) if len(sys.argv)>2 and sys.argv[2] else ()
    seen,sk=reach(roots,stop)
    c,files,out=stats(seen)
    print('reachable',len(seen)); print(dict(c))
    print('files', files.most_common(40))
    print('n_opaque',len(out['opaque']))
    for o in sorted(out['opaque']): print('  OPQ',d[o]['kind'],o)
    print('skipped(log/fmt/serde/hash) distinct',len(sk))
