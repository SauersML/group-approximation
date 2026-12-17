# Three Fleming-Viot particles in a narrow wedge

`concavity.py` tests one statement that belongs to the page `fleming-viot-particles-in-plane-lipschitz-domains`.

Three particles move between two walls. When one hits a wall it is reborn at the place of one of the other two. Is the chance that all particles in the end descend from particle 1 a concave function of the starting point of particle 1?
If so, three particles move away from the tip of a wedge whose opening is small enough (to first order in the opening).

The program solves an exact linear equation for a chain of `n` sites, by iteration in floating point. It is a test, not a proof. One positive value of `largest L_xW` that stays when `n` grows refutes the statement.
Coarse chains are misleading here: a related sign looked right up to 12 sites and was wrong from 14 on.

Run: `python3 concavity.py 3 5 9 15 21 29 37 51 75 101` (needs numpy).
