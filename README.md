# The Pythagorean Theorem in Lean 4

A complete, compiling Lean 4 proof of the Pythagorean theorem, plus a plain-English walkthrough and a beginner-friendly introduction to Lean. No Mathlib needed: the proof uses only Lean core.

## How to check the proof

- Lean version: **4.36.0** (`leanprover/lean4:v4.36.0`)
- Mathlib version: **none** (this proof uses only Lean core)
- Check command: `lean Pythagorean.lean`
- Expected output: one line, `'pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound]`, and exit code 0. No errors, no `sorry`, no new axioms. Those three axioms are Lean's own standard axioms, not anything added by this proof.

## The theorem, in plain English

Take two arrows (vectors) in a flat plane that meet at a right angle. Call them **u** and **v**. Add them tip to tail and you get a third arrow, the diagonal **u + v**. The theorem says:

> The squared length of the diagonal equals the sum of the squared lengths of the two sides: |u + v|^2 = |u|^2 + |v|^2.

If you draw the right triangle with legs u and v, the diagonal is the hypotenuse, so this is the familiar a^2 + b^2 = c^2. The famous 3-4-5 triangle is the special case: a leg of 3 and a leg of 4 give a hypotenuse of 5, because 3^2 + 4^2 = 9 + 16 = 25 = 5^2. The file checks this too: the vector (3, 4) has squared length 25.

In the Lean file the theorem is:

```lean
theorem pythagoras (u v : Rat × Rat) (h : dot u v = 0) :
    normSq (vecAdd u v) = normSq u + normSq v
```

Read it as: "For any two vectors u and v of rational coordinates, if their dot product is zero (that is the precise way of saying they are perpendicular), then the squared length of their sum equals the sum of their squared lengths." Vectors use rational coordinates (`Rat`) so that every step stays inside Lean core, with no extra library.

## Walkthrough: how the proof works, step by step

### Step 1. The dot product and the squared length (`dot`, `normSq`)

```lean
def dot (u v : Rat × Rat) : Rat :=
  u.1 * v.1 + u.2 * v.2

def normSq (u : Rat × Rat) : Rat :=
  dot u u
```

A vector is a pair of numbers, its x and y coordinates: `u.1` is the first coordinate, `u.2` is the second. The **dot product** multiplies matching coordinates and adds the results. The **squared length** of a vector is its dot product with itself, which is just x^2 + y^2. For example, the vector (3, 4) has squared length 3 * 3 + 4 * 4 = 25.

Two vectors are perpendicular exactly when their dot product is zero. That is the hypothesis `h : dot u v = 0` in the theorem: it says u.1 * v.1 + u.2 * v.2 = 0.

### Step 2. Adding vectors (`vecAdd`)

```lean
def vecAdd (u v : Rat × Rat) : Rat × Rat :=
  (u.1 + v.1, u.2 + v.2)
```

Adding two vectors means adding their coordinates separately. Lean core does not come with addition for pairs built in, so the file defines it. The diagonal u + v is therefore the pair (u.1 + v.1, u.2 + v.2).

### Step 3. Expanding a square (`sq_add`)

```lean
theorem sq_add (a b : Rat) : (a + b) * (a + b) = a * a + b * b + (a * b + a * b) := by
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a]
  ac_rfl
```

This is the algebra heart of the proof, and it is worth doing slowly. Expanding (a + b)^2 gives four pieces: a * a, a * b, b * a, and b * b. The middle two are equal (multiplication does not care about order), so the total is a^2 + b^2 plus twice the cross term a * b. In ordinary algebra you would write 2ab; here it is written as (a * b + a * b) because Lean core has no `two_mul` lemma to rewrite 2 * x as x + x, and spelling the sum out keeps the proof inside core.

The two tactic lines do exactly that expansion. `rw` rewrites using the distributive laws from Lean core: `Rat.add_mul` turns (a + b) * c into a * c + b * c, `Rat.mul_add` turns a * (b + c) into a * b + a * c, and `Rat.mul_comm b a` turns b * a into a * b. After those rewrites both sides of the equation are the same four pieces in a different order, and `ac_rfl` finishes the job: it is a tactic that proves two expressions equal when they differ only by regrouping or reordering additions and multiplications.

### Step 4. The cross terms cancel (`h2`)

```lean
  have huv : u.1 * v.1 + u.2 * v.2 = 0 := h
  have h2 : (u.1 * v.1 + u.1 * v.1) + (u.2 * v.2 + u.2 * v.2) = 0 := by
    calc (u.1 * v.1 + u.1 * v.1) + (u.2 * v.2 + u.2 * v.2)
        = (u.1 * v.1 + u.2 * v.2) + (u.1 * v.1 + u.2 * v.2) := by ac_rfl
      _ = 0 + 0 := by rw [huv]
      _ = 0 := by rw [Rat.add_zero]
```

This is where perpendicularity does its work. Expanding |u + v|^2 produces two cross terms: one from the x coordinates (u.1 * v.1, appearing twice) and one from the y coordinates (u.2 * v.2, appearing twice). The claim `h2` says those four pieces add up to zero.

Why? Regroup them: (u.1 * v.1 + u.1 * v.1) + (u.2 * v.2 + u.2 * v.2) is the same sum as (u.1 * v.1 + u.2 * v.2) + (u.1 * v.1 + u.2 * v.2), which is the dot product plus itself. But the dot product is zero by hypothesis, so this is 0 + 0, which is 0. The `calc` block writes that chain of equalities out, one step per line, and each step is justified: `ac_rfl` for the regrouping, `rw [huv]` for replacing the dot product by 0, `rw [Rat.add_zero]` for 0 + 0 = 0.

### Step 5. Putting it together (`pythagoras`)

```lean
  show (u.1 + v.1) * (u.1 + v.1) + (u.2 + v.2) * (u.2 + v.2)
      = (u.1 * u.1 + u.2 * u.2) + (v.1 * v.1 + v.2 * v.2)
  rw [sq_add, sq_add]
  calc (u.1 * u.1 + v.1 * v.1 + (u.1 * v.1 + u.1 * v.1))
        + (u.2 * u.2 + v.2 * v.2 + (u.2 * v.2 + u.2 * v.2))
      = (u.1 * u.1 + u.2 * u.2) + (v.1 * v.1 + v.2 * v.2)
        + ((u.1 * v.1 + u.1 * v.1) + (u.2 * v.2 + u.2 * v.2)) := by ac_rfl
    _ = (u.1 * u.1 + u.2 * u.2) + (v.1 * v.1 + v.2 * v.2) + 0 := by rw [h2]
    _ = (u.1 * u.1 + u.2 * u.2) + (v.1 * v.1 + v.2 * v.2) := by rw [Rat.add_zero]
```

The `show` line unfolds the definitions: the squared length of the diagonal is (u.1 + v.1)^2 + (u.2 + v.2)^2, and the right side is the sum of the two squared lengths. Then `rw [sq_add, sq_add]` expands both squares using Step 3, and the `calc` chain regroups the eight pieces into (the two squared lengths) plus (the cross terms), replaces the cross terms by 0 using Step 4, and drops the trailing + 0. What remains is exactly the claimed equality.

### Step 6. The 3-4-5 check and the axiom audit

```lean
example : normSq ((3, 4) : Rat × Rat) = 25 := by native_decide

#print axioms pythagoras
```

The example is a concrete sanity check: the 3-4-5 triangle really does satisfy the formula. `native_decide` evaluates the arithmetic directly. The last line asks Lean to print every axiom the proof depends on. It prints only `propext`, `Classical.choice`, and `Quot.sound`, which are Lean's own built-in axioms. There is no `sorryAx`, which is the marker Lean inserts when a proof contains a hole, and no axiom invented by this file.

## How Lean works: a beginner's guide

### What a proof assistant is

Lean is a **proof assistant**: a program that checks mathematical proofs the way a compiler checks code. You write a statement and a proof in Lean's language, and Lean either accepts it (the proof is correct) or reports errors at the exact lines that fail. Nothing is taken on trust. A proof that Lean accepts is guaranteed correct relative to Lean's small set of built-in axioms, in the same way a program that compiles is guaranteed to obey the rules of its language.

### Types and propositions

In Lean, every value has a **type**. The number 3 has type `Rat` (a rational number) in this proof; the pair (3, 4) has type `Rat × Rat`. A mathematical statement is also a type: the type of all proofs of that statement. To prove `pythagoras`, you must produce a value of that type, and the only way to produce one is to follow the rules. This idea is called "propositions as types": a theorem is a type, and a proof is a program that has that type. If the program type-checks, the theorem is true.

### Tactics

Most Lean proofs are written with **tactics**, which are commands that transform the current goal. In this file you can see:

- `rw [Rat.add_mul]` rewrites the goal using a named equality, like a careful find-and-replace.
- `ac_rfl` proves an equality that holds by regrouping or reordering.
- `calc` chains equalities step by step, with a justification for each step.
- `have h2 : ... := by ...` proves a helper fact first and then uses it.
- `show ...` restates the goal in an unfolded form that is definitionally the same.
- `native_decide` proves a concrete arithmetic fact by evaluating it.

Each tactic either makes progress or fails loudly. There is no step where Lean guesses and moves on.

### The kernel

Behind the tactics sits the **kernel**, a small, carefully audited checker at the heart of Lean. Tactics are allowed to be clever, but whatever they produce must pass the kernel's independent check. The kernel re-verifies every proof from scratch, using only the basic rules of Lean's type theory. That separation is the whole point: you can trust a Lean proof because the part that must be correct (the kernel) is tiny, while the part that is allowed to be complicated (the tactics) cannot smuggle in a false step.

### What Mathlib is

**Mathlib** is the community library of mathematics built on top of Lean: hundreds of thousands of theorems, from basic algebra to advanced research topics, all checked by the same kernel. This proof deliberately does not use it, so that the file can be checked with a bare Lean install. In practice, most real Lean work imports Mathlib, because it provides the notation (like `ℚ` for rationals), the lemmas (like `add_mul` for any ring), and the automation (like the `ring` tactic) that make larger proofs practical.

## Where Lean is used beyond this proof

- **Research mathematics.** Large results are now formalized in Lean, including the proof of Fermat's Last Theorem (an ongoing multi-year project), the Liquid Tensor Experiment in condensed mathematics, and the full classification of finite simple groups efforts. Formalization turns a published proof into a machine-checked artifact that can be built on without re-verifying it by hand.
- **Verifying software and hardware.** The same kernel that checks a geometry proof can check that a program or a circuit behaves as specified. Lean and its relatives are used to prove that compilers, operating system kernels, and cryptographic routines do what they claim, so bugs are caught by proof rather than by testing alone.
- **Cryptography.** Protocol designers formalize security arguments so that a claimed security property is a checked theorem, not an informal argument. A verified implementation plus a verified proof removes whole classes of implementation mistakes.
- **AI theorem proving.** Systems that prove theorems automatically are trained and evaluated on Lean, because Lean gives an unambiguous verdict: a proof either compiles or it does not. The growing corpus of formalized mathematics in Mathlib is the training ground for this field.
- **Teaching.** Lean is used in classrooms to teach proof itself. A student who writes a proof in Lean gets immediate, precise feedback on exactly which step is wrong, which makes the structure of mathematical argument visible in a way pen and paper cannot.

## Files

- `Pythagorean.lean` - the proof (Lean core only, no Mathlib).
- `README.md` - this file: walkthrough, Lean introduction, and uses of Lean.
