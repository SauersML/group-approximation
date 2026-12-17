# Prints the list of tasks, one per line:  name <tab> megabytes <tab> command <tab> round
#   python3 tasks.py first          200 maps in the wide strip for the height of the box of 2019
#   python3 tasks.py full           main run and large box, numbers of maps of the changed plan
#   python3 tasks.py now            control and start from a line
#   python3 tasks.py box FILE...    box of 2019; FILE = output of "first"
# Round 1 holds a tenth of the maps of every part, round 2 the next tenth, and so on. The numbers of maps are those of README.md.
import gzip, math, sys
SECONDS = 600                       # aimed at for one task
PER_TOWN = 3e-6                     # seconds for one town and both networks, a guess; only the size of the tasks depends on it
def strip(r): return math.ceil(2 * r ** (2 / 3)) + 20
def ends(r): return 20 + math.ceil(math.sqrt(r))
CONTROL = [round(math.sqrt(6) * w) for w in range(10, 1000, 12)]
tasks = []
def add(kind, r, maps, towns, command, start=0, tail=''):
    n = max(1, min(max(1, maps // 10), int(SECONDS / (towns * PER_TOWN))))
    k = 0
    while k < maps:
        m = min(n, maps - k)
        tasks.append((towns * m, '%s-%05d-%06d' % (kind, r, start + k), int(60 * towns / 1e6) + 50, command % (m, start + k) + tail, 1 + 10 * k // maps))
        k += m
what = sys.argv[1]
if what == 'first':
    for r in (24, 98, 392, 1568):
        add('first', r, 200, 2 * strip(r) * (r + 2 * ends(r)), './routes %d %%d %%d 2 0' % r, start=900000)
elif what == 'full':
    for j in range(4, 15):
        r = 2 ** j
        add('main', r, {256: 80000, 512: 80000, 1024: 80000, 4096: 10000, 8192: 4000, 16384: 4000}.get(r, 20000), 2 * strip(r) * (r + 2 * ends(r)), './routes %d %%d %%d' % r)
    for r in (256, 512, 1024):
        H, m = max(int(.55 * r) + 15, strip(r)), max(int(.22 * r) + 15, ends(r))
        add('wide', r, 2000, 3 * H * (r + 2 * m), './routes wide %d %%d %%d' % r)
elif what == 'now':
    for r in CONTROL:
        add('control', r, 2000, 2 * strip(r) * (r + 2 * ends(r)), './routes %d %%d %%d 2 0' % r)
    for n, maps in ((1024, 400), (4096, 100), (16384, 40)):
        Y = math.ceil(2 * n ** (2 / 3))
        add('line', n, maps, 2 * (Y + strip(n)) * (n + 2 * ends(n)), './routes line %d %%d %%d' % n)
elif what == 'box':
    far = {}
    for f in sys.argv[2:]:
        with (gzip.open(f, 'rt') if f.endswith('.gz') else open(f)) as h:
            for l in h:
                w = l.split()
                if len(w) == 8:
                    far.setdefault(w[2], {}).setdefault(int(w[0]), []).append(float(w[4]))
    def power(pts):                 # least squares in the logarithms: a r^p
        X, Y = [math.log(r) for r, _ in pts], [math.log(v) for _, v in pts]
        mx, my = sum(X) / len(X), sum(Y) / len(Y)
        p = sum((x - mx) * (y - my) for x, y in zip(X, Y)) / sum((x - mx) ** 2 for x in X)
        return math.exp(my - p * mx), p
    for net in sorted(far):
        mean, dev = [], []
        for r, v in sorted(far[net].items()):
            m = sum(v) / len(v)
            mean.append((r, m)); dev.append((r, math.sqrt(sum((x - m) ** 2 for x in v) / (len(v) - 1))))
        (a, p), (b, q) = power(mean), power(dev)
        print('%s: mean %.3f r^%.3f, standard deviation %.3f r^%.3f' % (net, a, p, b, q), file=sys.stderr)
        for r in CONTROL:
            half = (a * r ** p + 6 * b * r ** q) / 2
            add('box' + net, r, 2000, 2 * max(2, half) * 1.1 * r, './routes box %d %%d %%d %.3f' % (r, half), tail=' | grep ' + net)
else:
    sys.exit('first | full | now | box FILE...')
for t in sorted(tasks, key=lambda t: (t[4], -t[0])):
    print('%s\t%d\t%s\t%d' % t[1:])
print('%d tasks, about %.0f hours of one core at %.0f microseconds for a town' % (len(tasks), sum(t[0] for t in tasks) * PER_TOWN / 3600, PER_TOWN * 1e6), file=sys.stderr)
