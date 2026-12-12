import csv
def read(name):
    with open(name) as f:
        return {int(row[0]):tuple(map(int,row[1:5])) for row in csv.reader(f) if row[0]!='N'}
a=read('out.csv')
b=read('replay.csv')
assert 10**9 in a and 10**9 in b
assert all(a[n]==b[n] for n in b)
print(len(b),'common checkpoints agree',b[10**9])
