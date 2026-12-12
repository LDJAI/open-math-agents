"""Binary local rules with bits toggled by a Boolean function of the past."""
from collections import Counter

IDENTITY = [((0, 0), (0, 1))]

def layer(mask, rule, radius, power, previous):
    def edge(state, bit):
        history, tail = state
        tail, output = previous[tail][bit ^ ((rule >> history) & 1)]
        return (((history * 2 + bit) & mask, tail), output)
    start = (0, 0)
    for _ in range(radius * power):
        start = edge(start, 0)[0]
    todo, number, table = [start], {start: 0}, []
    for state in todo:
        row = []
        for bit in (0, 1):
            child, out = edge(state, bit)
            if child not in number:
                number[child] = len(todo)
                todo.append(child)
            row.append((number[child], out))
        table.append(row)
    classes = [0] * len(table)
    while True:
        codes = {}
        labels = []
        for (i, a), (j, b) in table:
            key = ((classes[i], a), (classes[j], b))
            labels.append(codes.setdefault(key, len(codes)))
        if labels == classes:
            return list(codes)
        classes = labels

def screen(r, rule):
    machine = IDENTITY
    sizes = []
    dip = False
    for m in range(1, 51):
        machine = layer((1 << r)-1, rule, r, m, machine)
        sizes.append(len(machine))
        if machine == IDENTITY:
            return 'identity after dip' if dip else 'identity'
        if len(machine) < m:
            dip = True
        if len(machine) > 128:
            break
    if dip:
        print('unresolved', r, rule, sizes)
        return 'unresolved dip'
    return 'cutoff'

for radius in (1, 2, 3, 4):
    rules = range(1 << (1 << radius))
    print(radius, len(rules), Counter(screen(radius, rule) for rule in rules), flush=True)
