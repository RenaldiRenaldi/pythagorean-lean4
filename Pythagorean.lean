/-
  Pythagorean theorem in Lean 4 (Lean core only, no Mathlib needed).

  Lean version: 4.36.0 (leanprover/lean4:v4.36.0)
  Mathlib version: none (this file uses only Lean core)
  Check it with: `lean Pythagorean.lean`

  Statement: for vectors u and v in the rational plane Rat x Rat, if u and v are
  perpendicular (their dot product is zero), then the squared length of the
  diagonal u + v equals the sum of the squared lengths of u and v:
    |u + v|^2 = |u|^2 + |v|^2.
  This is the Pythagorean theorem in vector form. In a right triangle, take
  u and v as the two legs meeting at the right angle; u + v is the hypotenuse
  vector, and the statement becomes a^2 + b^2 = c^2.
-/

/-- The dot product of two vectors in the rational plane. -/
def dot (u v : Rat × Rat) : Rat :=
  u.1 * v.1 + u.2 * v.2

/-- The squared length of a vector: the dot product of the vector with itself. -/
def normSq (u : Rat × Rat) : Rat :=
  dot u u

/-- Expanding a square: (a + b) * (a + b) = a * a + b * b + (a * b + a * b). -/
theorem sq_add (a b : Rat) : (a + b) * (a + b) = a * a + b * b + (a * b + a * b) := by
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a]
  ac_rfl

/-- Coordinate-wise addition of two vectors in the rational plane.
    (Lean core has no `Add` instance for pairs, so we define it ourselves.) -/
def vecAdd (u v : Rat × Rat) : Rat × Rat :=
  (u.1 + v.1, u.2 + v.2)

/-- The Pythagorean theorem: perpendicular vectors satisfy |u + v|^2 = |u|^2 + |v|^2. -/
theorem pythagoras (u v : Rat × Rat) (h : dot u v = 0) :
    normSq (vecAdd u v) = normSq u + normSq v := by
  have huv : u.1 * v.1 + u.2 * v.2 = 0 := h
  have h2 : (u.1 * v.1 + u.1 * v.1) + (u.2 * v.2 + u.2 * v.2) = 0 := by
    calc (u.1 * v.1 + u.1 * v.1) + (u.2 * v.2 + u.2 * v.2)
        = (u.1 * v.1 + u.2 * v.2) + (u.1 * v.1 + u.2 * v.2) := by ac_rfl
      _ = 0 + 0 := by rw [huv]
      _ = 0 := by rw [Rat.add_zero]
  show (u.1 + v.1) * (u.1 + v.1) + (u.2 + v.2) * (u.2 + v.2)
      = (u.1 * u.1 + u.2 * u.2) + (v.1 * v.1 + v.2 * v.2)
  rw [sq_add, sq_add]
  calc (u.1 * u.1 + v.1 * v.1 + (u.1 * v.1 + u.1 * v.1))
        + (u.2 * u.2 + v.2 * v.2 + (u.2 * v.2 + u.2 * v.2))
      = (u.1 * u.1 + u.2 * u.2) + (v.1 * v.1 + v.2 * v.2)
        + ((u.1 * v.1 + u.1 * v.1) + (u.2 * v.2 + u.2 * v.2)) := by ac_rfl
    _ = (u.1 * u.1 + u.2 * u.2) + (v.1 * v.1 + v.2 * v.2) + 0 := by rw [h2]
    _ = (u.1 * u.1 + u.2 * u.2) + (v.1 * v.1 + v.2 * v.2) := by rw [Rat.add_zero]

/-- The classic 3-4-5 triangle: the vector (3, 4) has squared length 25. -/
example : normSq ((3, 4) : Rat × Rat) = 25 := by native_decide

/- The proof uses no `sorry` and no new axioms. This line prints the axioms
   the proof depends on (only the standard ones: propext, Classical.choice,
   Quot.sound). -/
#print axioms pythagoras
