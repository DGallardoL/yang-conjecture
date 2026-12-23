"""List the steps of a log, or print some of them in full.
python3 show.py session.jsonl              list of all steps
python3 show.py session.jsonl 129 131      events 129 to 131 in full
"""
import json, sys
E = [json.loads(l) for l in open(sys.argv[1], encoding='utf-8')]
if len(sys.argv) < 3:
    for e in E:
        i = e.get('input') or {}
        print(e['n'], e['time'][:19], e['kind'], e.get('tool', ''), '|',
              i.get('description') or e.get('removed') or e.get('text', '')[:100].replace('\n', ' '))
else:
    for e in E[int(sys.argv[2])-1:int(sys.argv[-1])]:
        print('=====', e['n'], e['time'], e['kind'], e.get('tool', ''))
        for k in ('source', 'text', 'input', 'output', 'removed'):
            v = e.get(k)
            if v: print(v if isinstance(v, str) else '\n'.join(f'{x}: {y}' for x, y in v.items()))
