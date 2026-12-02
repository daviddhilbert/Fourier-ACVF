#!/usr/bin/env python3
"""Write blueprint/src/common.tex (theorem environments and the paper's macros used by the nodes) and
the list of environments in blueprint/src/web.tex.

Macros come from the preamble of paper/fourier-acvf.tex, rewritten with commands that both LaTeX and
MathJax know (\\operatorname, \\mathbb for \\mathds, \\boldsymbol for \\bm). Only macros used in
nodes.json or sections.json (directly or through another macro) are written.
usage: make_common.py [ROOT]   (default: the repository root)
"""
import json, re, sys, pathlib

root = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[2]
paper = (root / 'paper/fourier-acvf.tex').read_text()
pre = paper[:paper.index('\\begin{document}')]
pre = re.sub(r'(?<!\\)%[^\n]*', '', pre)

defs = {}  # name -> (nargs, body)


def grab(s, i):
    """Balanced {...} starting at s[i] == '{'; return (content, end index)."""
    assert s[i] == '{', s[i:i + 20]
    depth, j = 0, i
    while True:
        c = s[j]
        if c == '\\':
            j += 2; continue
        if c == '{': depth += 1
        elif c == '}':
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
        j += 1


for m in re.finditer(r'\\DeclareMathOperator\*?\{\\([A-Za-z]+)\}', pre):
    body, _ = grab(pre, m.end())
    defs[m[1]] = (0, '\\operatorname{' + body + '}')
for m in re.finditer(r'\\newcommand\{\\([A-Za-z0-9]+)\}(\[(\d)\])?', pre):
    body, _ = grab(pre, m.end())
    defs[m[1]] = (int(m[3] or 0), body)

SKIP = {'p', 'omin', 'bmin', 'cmin', 'vmin', 'T', 'NN', 'aldash', 'bedash', 'omdash', 'gadash',
        'disa', 'disb', 'disc', 'disd', 'dise', 'dish', 'diso', 'disr', 'diss', 'dist'}
OVERRIDE = {'bm': (1, '\\boldsymbol{#1}'), 'abs': (1, '\\left\\vert #1\\right\\vert'),
            'Check': (1, '\\check{#1}')}  # \\Check is from amsxtra, which the paper loads through amsart

PROVIDE = {'Check'}  # defined by some LaTeX setups already; keep theirs
for name, d in OVERRIDE.items():
    defs[name] = d


def clean(body):
    body = body.replace('\\mathds', '\\mathbb').replace('\\textup', '\\mathrm').replace('\\!', '').replace('\\negthickspace', '')
    body = re.sub(r'\\mathbb\s*([A-Za-z])', r'\\mathbb{\1}', body)
    return body


texts = []
for n in json.loads((root / 'blueprint/nodes.json').read_text()):
    texts += [n.get('statement') or '', n.get('proof') or '', n.get('scope_note') or '', n.get('title') or '']
for s in json.loads((root / 'blueprint/sections.json').read_text()):
    texts += [s['intro'], s['title']]
text = '\n'.join(texts)

used, todo = set(), set(re.findall(r'\\([A-Za-z]+)', text))
while todo:
    name = todo.pop()
    if name in defs and name not in used and name not in SKIP:
        used.add(name)
        todo |= set(re.findall(r'\\([A-Za-z]+)', defs[name][1]))

lines = [
    '% Theorem environments of the blueprint and the macros of the paper that the nodes use.',
    '% Generated from the preamble of paper/fourier-acvf.tex; see blueprint/README.md.',
    '\\theoremstyle{definition}',
    '\\newtheorem{theorem}{Theorem}[section]',
    '\\newtheorem{definition}[theorem]{Definition}',
    '\\newtheorem{lemma}[theorem]{Lemma}',
    '\\newtheorem{proposition}[theorem]{Proposition}',
    '\\newtheorem{corollary}[theorem]{Corollary}',
    '\\newtheorem{remark}[theorem]{Remark}',
    '\\newtheorem{notation}[theorem]{Notation}',
    '\\newtheorem{convention}[theorem]{Convention}',
    '\\newtheorem{example}[theorem]{Example}',
    '\\newtheorem{question}[theorem]{Question}',
]
# Lettered and unnumbered items get unnumbered environments with the paper's heading.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check  # noqa: E402
NUMBERED = ['definition', 'lemma', 'proposition', 'theorem', 'corollary', 'remark', 'notation', 'convention',
            'example', 'question']
extra = {}
for n in json.loads((root / 'blueprint/nodes.json').read_text()):
    if not isinstance(check.item_number(n)[1], int):
        extra.setdefault(check.env_name(n), n['number'])
# Each gets its own counter, printed empty: an unnumbered (starred) environment steps no counter, so a
# \\label inside it would attach to the previous numbered item and the renderer's graph would get a loop.
for env, heading in extra.items():
    lines += [f'\\newtheorem{{{env}}}{{{heading}}}', f'\\renewcommand{{\\the{env}}}{{}}']
web = root / 'blueprint/src/web.tex'
web.write_text(re.sub(r'thms=[A-Za-z+]+', 'thms=' + '+'.join(NUMBERED + list(extra)), web.read_text(), count=1))
order = [n for n in defs if n in used]
# a macro must be defined after the macros it uses
done, out = set(), []
while len(done) < len(order):
    for n in order:
        if n in done:
            continue
        deps = set(re.findall(r'\\([A-Za-z]+)', defs[n][1])) & set(order)
        if deps <= done | {n}:
            k, body = defs[n]
            arg = f'[{k}]' if k else ''
            command = 'providecommand' if n in PROVIDE else 'newcommand'
            out.append(f'\\{command}{{\\{n}}}{arg}{{{clean(body)}}}')
            done.add(n)
lines += out
lines += ['\\title{Fourier transform of the additive group in algebraically closed valued fields\\\\\\large Lean formalization blueprint}',
          '\\author{}', '\\date{}']
(root / 'blueprint/src/common.tex').write_text('\n'.join(lines) + '\n')
print(len(out), 'macros:', ' '.join(sorted(used)))
CLASH = {'gt', 'lt', 'ge', 'le', 'dim', 'deg', 'det', 'ker', 'hom', 'exp', 'log', 'max', 'min', 'sup', 'inf',
         'lim', 'Pr', 'gcd', 'arg', 'dot', 'bar', 'vec', 'hat', 'tilde', 'S', 'P', 'L', 'O', 'H', 'c', 'b', 'd', 't',
         'v', 'u', 'r', 'k', 'l', 'i', 'j', 'o', 'a', 'AA', 'aa', 'ae', 'AE', 'oe', 'OE', 'ss', 'dag', 'ddag', 'th',
         'Re', 'Im', 'wp', 'det', 'mod', 'bmod', 'pmod', 'sec', 'csc', 'cot', 'sin', 'cos', 'tan', 'top', 'bot'}
print('names that may clash with LaTeX or MathJax:', sorted(used & CLASH))
missing = sorted(set(re.findall(r'\\([A-Za-z]+)', text)) - used)
print('commands not defined by the paper (must be standard):', ' '.join(missing))
