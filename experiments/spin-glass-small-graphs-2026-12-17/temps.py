"""temps.py : couplings +-1 at temperature T.  The ferromagnet with tanh K = tanh(1/T)^2 is at its critical point K_c for this T.
K_c on Z^2 is log(1+sqrt 2)/2 (Onsager); on Z^3 it is 0.22165 (known from simulation only)."""
from math import atanh, log, sqrt, tanh

for name, Kc in (("Z^2", log(1 + sqrt(2)) / 2), ("Z^3", 0.22165)):
    print(name, "K_c %.5f" % Kc, "tanh K_c %.5f" % tanh(Kc), "T = %.4f" % (1 / atanh(sqrt(tanh(Kc)))))
