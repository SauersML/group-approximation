VERDICT: correct
REVIEWER: oa-reader-r1
PROVER: ga-cite-rings

Second reading, after repairs. Repaired before: the comparison with the absolute Galois group had a gap (the perfect closure is not a function field, so an example of two function fields was needed), and the title and text did not say that the product of the two K-groups is part of the data.
Read: the claim page, the route, the introduction of the paper, the abstract in OpenAI's list of manuscripts, and OpenAI's page on the scope of the Lean files of this family (009).
Agrees: the hypotheses, the definition of "compatible", the description of the two K-groups, and the theorem. The paper states uniqueness among isomorphisms that carry k to k'; every field isomorphism does so, because k is the intersection of the fields K^(p^m), as the paper says. So the page is not stronger than the source. Date, paper title, PDF name, credit and the sentence on Lean are right.
The example, checked line by line. With c = a t^p the equation divided by a is a^(p-1) (b - t^(p^2)) = (t - b)^p = a^p r^p, so b - t^(p^2) = a r^p; with b = t - a r this gives a (r + r^p) = t - t^(p^2). Here r + r^p is not zero, since otherwise t and so c/a would be constant. So a, b, c lie in k(r, t). Also t^p = c/a and r^p = (t^p - b^p)/a^p lie in K. So K lies between k(r^p, t^p) and k(r, t), the extension is purely inseparable, and the Galois groups agree.
For odd p a linear change of coordinates turns the surface into the Fermat surface of degree p + 1, which is smooth; for p >= 3 the degree is at least four, so K is not rational. By the theorem the K-theoretic data of K and k(r, t) differ. The identities were also tested by computer in finite fields for p = 3 and 5.
The sentence on Shioda is careful enough: public bibliographic sources credit him (1974) with the unirationality of these Fermat surfaces, and the page says that his paper was not read.
Not checked: the proof, the sections after the introduction, the Lean files, Shioda's paper itself, and the commit number.
