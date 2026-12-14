# What would a fake pair of infinite tapes have to do?

Imagine a machine with two infinite rows of bits. An instruction looks at just enough of the beginning of each row to choose a rule. It replaces those beginnings and leaves the rest alone. You must be able to undo it. In particular, you can pick up the front bit of one row and push it onto the other. The collection of these reversible instructions is called **2V**.

A simulation should pass two tests. Whenever two programs do the very same thing on all tapes, their simulations should agree. And at least one real distinction should survive. Ask only that every *fixed* test gets arbitrarily accurate as the simulator grows. There is no limit on how quickly it can grow.

[The proposed proof](short-whole.md) says even that is impossible. Here is a guide to what to look for. The calculations still require linear algebra.

## One test for three simulators

Start with finite-dimensional rotations, allowing complex coordinates. See how far they miss a rule by measuring the average squared miss on the coordinate axes. This includes permutations of a finite set: each point either stays where it should or contributes exactly two. The tricky case is a simulator judged on its **worst** direction. Couldn't it hide its only real action in one corner, invisible to the average?

Use instructions that are switches: pressing twice does nothing. A nearly perfect switch in the worst-direction test can be snapped to an exact switch. Discard all directions fixed by every switch. Nothing can enter or leave those idle seats. If any seats remain, with ten switches, for instance, some switch must reverse at least a tenth of the remaining dimensions. Otherwise their reversed spaces couldn't span the room. Now even an average detects the action. This is why the proof needs only the average test.

## Why two tapes?

Suppose the first twenty bits of the first row are a room number. You want the same instruction performed in each of a million rooms, without disturbing the room number. Listing the rooms is hopeless. Park the number on the other tape, do the instruction, put it back. Parking reverses it, so the return journey undoes the reversal. The proof also handles instructions that change how many bits they read or write.

The cost is proportional to **twenty**. But imagine detecting the effect in just one room at a time. For each switch, split a movement into the part it preserves and the part it reverses: take half the sum and half the difference. Repeat across rooms. The squared sizes add up exactly. In particular the bill for the parts reversed in just one room cannot exceed the bill for the whole movement. When the same operation in all rooms is cheap, a typical single-room part must be tiny. Averaging over the other rooms turns this into a way to move a test from one half of the tapes to the other while making its unwanted motions small.

## The challenge that a finite simulator can’t pass

The final argument needs a way to compare two collections of matrix moves without counting how many moves they contain. Ask how well a linear rule predicts products, charging both for mistakes and for the size of the rule. The charge is chosen so that swapping the two collections makes the two optimal bills add to **one**. One side can keep its bill at most half against all opposing tests. Otherwise, mix the tests it fails in proportion to how badly its best compromise fails them. That mixture wins from the other side.

Now make many disjoint copies of the winner and pool them. Challenge the pool to handle an extra move before its usual input. The extra move is hidden: sometimes nothing, sometimes one or two ordinary moves, sometimes a special switch followed by an ordinary move. Each copy can be left out of the challenge at negligible cost. That makes the challenge transportable to the other side of that copy. So the pool still pays at most half, up to tiny errors.

But if we **tell** the predictor which extra move happened, its best bill is already half. Hiding the move therefore costs almost nothing. For squared error, using a rule other than the best one costs exactly a squared distance from the best rule. One rule must almost do all the jobs at once.

Here's the trap. Reserve a room for two moves whose order matters. Those moves barely disturb the pool because its copies are elsewhere. Yet handling the hidden move makes the predictor pass one of the two moves through its predictions, while the other can already pass through. Comparing the two orders forces them to agree on the part the predictor sees. Could that part be negligible? This is the hardest check: sort the predictions by size. The estimate controls one triangle of a table of pairwise inner products. Its mirror gives the other triangle. Reading products backwards recovers what sorting omitted. The total difference between the two orders has to vanish.

We chose the two moves precisely because their order mattered. In 2V any one such distinction detects a nontrivial simulation: the standard simplicity theorem makes every instruction a finite product of relabelings of that distinction and its inverse. Thus the simulator has lost everything.

This is a reading aid, not a replacement for the estimates. In particular the trick with the idle seats uses worst-direction accuracy **before** restriction. And the number of rooms is fixed **before** asking for a sufficiently accurate simulator. Neither step gets to depend on the dimension it finds.