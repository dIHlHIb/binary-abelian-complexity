import Std

/-!
# A negative answer to Conjecture 10 of Blanchet-Sadri, Seita and Wise

F. Blanchet-Sadri, D. Seita and D. Wise, *Computing abelian complexity of binary uniform
morphic words*, Theoretical Computer Science 640 (2016) 41-51, Section 8, conjecture that for
every binary uniform morphism of length `q` the first differences of three functions are
`q`-automatic: the least and the greatest number of zeros in a factor of length `n`, and the
abelian complexity. For every `q ≥ 16` this file gives a morphism for which all three fail.

Part 1 has all definitions that occur in the final statements. The final statements are in
Part 8: `main_theorem`, `fixed_point_exists`, `counts_exist`, `counterexample` and
`conjecture10_false`. Part 9 has the lengths at which the differences change, and checks of the
definitions. Parts 2 to 7 are the proof. Lean 4.19.0, core and Std only.
-/

set_option autoImplicit false

namespace AbelianConjecture

/-! ## Part 1. Definitions used in the statements -/

/-- An infinite binary word. `false` is the letter 0 and `true` is the letter 1. -/
abbrev Word := Nat → Bool

/-- The factor `x[i] x[i+1] ... x[i+n-1]` of length `n`. -/
def factor (x : Word) (i n : Nat) : List Bool := (List.range n).map fun k => x (i + k)

/-- `x` is a fixed point of the morphism `φ` of constant length `q`: for every `n` the image
of the prefix of length `n` is the prefix of length `q * n`. -/
def FixedPoint (q : Nat) (φ : Bool → List Bool) (x : Word) : Prop :=
  (∀ e, (φ e).length = q) ∧ ∀ n, (factor x 0 n).flatMap φ = factor x 0 (q * n)

/-- `f n` is the least number of zeros in a factor of length `n`, for every `n`. -/
def MinZeros (x : Word) (f : Nat → Nat) : Prop :=
  ∀ n, (∃ i, (factor x i n).count false = f n) ∧ ∀ i, f n ≤ (factor x i n).count false

/-- `f n` is the greatest number of zeros in a factor of length `n`, for every `n`. -/
def MaxZeros (x : Word) (f : Nat → Nat) : Prop :=
  ∀ n, (∃ i, (factor x i n).count false = f n) ∧ ∀ i, (factor x i n).count false ≤ f n

/-- `f` is the abelian complexity: `f n` is the number of factors of length `n` counted up to
permutation. There is a list of `f n` factors of length `n`, no two of them permutations of
each other, such that every factor of length `n` is a permutation of one in the list. -/
def AbelianComplexity (x : Word) (f : Nat → Nat) : Prop :=
  ∀ n, ∃ l : List (List Bool), l.length = f n ∧
    l.Pairwise (fun u v => ¬ u.Perm v) ∧
    (∀ u ∈ l, ∃ i, u = factor x i n) ∧
    ∀ i, ∃ u ∈ l, (factor x i n).Perm u

/-- The forward difference `f (n+1) - f n`, an integer. -/
def diff (f : Nat → Nat) (n : Nat) : Int := (f (n + 1) : Int) - (f n : Int)

/-- The ordinary base-`q` digits of `n`, most significant first (for `q ≥ 2`; zero is `[0]`). -/
def digits (q n : Nat) : List Nat :=
  if _h : 2 ≤ q ∧ q ≤ n then digits q (n / q) ++ [n % q] else [n]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- `f` is `q`-automatic: a finite automaton with output, with states `Fin s`, reads the
base-`q` digits of `n` and its final state determines `f n`. -/
def Automatic (q : Nat) (f : Nat → Int) : Prop :=
  ∃ (s : Nat) (start : Fin s) (step : Fin s → Nat → Fin s) (out : Fin s → Int),
    ∀ n, f n = out ((digits q n).foldl step start)

/-- `h 0 + ... + h (m-1)`. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, h => sumTo m h + h m

/-- `f` is `q`-regular: there are finitely many integer sequences `g 0, ..., g (m-1)` such that
every section `n ↦ f (q^k n + r)`, `r < q^k`, is an integer combination of them. The `g i` need
not be combinations of sections themselves. So this asks no more than the usual definition, by
which the sections generate a finitely generated module, and `¬ Regular q f` excludes that too. -/
def Regular (q : Nat) (f : Nat → Int) : Prop :=
  ∃ (m : Nat) (g : Nat → Nat → Int), ∀ k r, r < q ^ k →
    ∃ c : Nat → Int, ∀ n, f (q ^ k * n + r) = sumTo m fun i => c i * g i n

/-- The hypotheses of Conjecture 10: `φ` is a morphism of constant length `q ≥ 2`, `x` is its
fixed point starting with 0 and contains both letters, and `zm`, `zM`, `rho` are its least and
greatest zero counts and its abelian complexity. -/
def Setting (q : Nat) (φ : Bool → List Bool) (x : Word) (zm zM rho : Nat → Nat) : Prop :=
  2 ≤ q ∧ FixedPoint q φ x ∧ x 0 = false ∧ (∃ i, x i = true) ∧
    MinZeros x zm ∧ MaxZeros x zM ∧ AbelianComplexity x rho

/-- Conjecture 10, first part. -/
def Conjecture10_min : Prop :=
  ∀ q φ x zm zM rho, Setting q φ x zm zM rho → Automatic q (diff zm)

/-- Conjecture 10, second part. -/
def Conjecture10_max : Prop :=
  ∀ q φ x zm zM rho, Setting q φ x zm zM rho → Automatic q (diff zM)

/-- Conjecture 10, third part. -/
def Conjecture10_rho : Prop :=
  ∀ q φ x zm zM rho, Setting q φ x zm zM rho → Automatic q (diff rho)

/-- The two images: the one-positions, from zero, are 2, 12 in the image of 0 and 6, 7, 8 in
the image of 1. All other letters are zero. -/
def image (q : Nat) (e : Bool) : List Bool :=
  (List.range q).map fun j => decide (j ∈ if e then [6, 7, 8] else [2, 12])

/-- `f` applied `k` times to `n`. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => f (iter f k n)

/-- Start at 1, apply `n ↦ q n - 2` exactly `a` times, then `n ↦ q n + 2` exactly `b` times. -/
def N (q a b : Nat) : Nat := iter (fun n => q * n + 2) b (iter (fun n => q * n - 2) a 1)

/-- Start at 1, apply `n ↦ q n + 2` exactly `a` times, then `n ↦ q n - 2` exactly `b` times. -/
def H (q a b : Nat) : Nat := iter (fun n => q * n - 2) b (iter (fun n => q * n + 2) a 1)

/-! ## Part 2. Counting ones -/

def one (e : Bool) (j : Nat) : Bool := decide (j ∈ if e then [6, 7, 8] else [2, 12])

theorem one_iff (e : Bool) (j : Nat) :
    one e j = true ↔ (e = true ∧ 6 ≤ j ∧ j ≤ 8) ∨ (e = false ∧ (j = 2 ∨ j = 12)) := by
  cases e <;> simp [one] <;> omega

def v (b : Bool) : Int := if b then 1 else 0

/-- Ones strictly before position `j` in the image of `e`. -/
def P (e : Bool) (j : Nat) : Int :=
  if e then (if 6 < j then 1 else 0) + (if 7 < j then 1 else 0) + (if 8 < j then 1 else 0)
  else (if 2 < j then 1 else 0) + (if 12 < j then 1 else 0)

theorem P_true (j : Nat) : P true j =
    (if 6 < j then 1 else 0) + (if 7 < j then 1 else 0) + (if 8 < j then 1 else 0) := rfl
theorem P_false (j : Nat) : P false j =
    (if 2 < j then 1 else 0) + (if 12 < j then 1 else 0) := rfl
theorem v_true : v true = 1 := rfl
theorem v_false : v false = 0 := rfl

theorem P_succ (e : Bool) (j : Nat) : P e (j + 1) = P e j + v (one e j) := by
  have h := one_iff e j
  cases hb : one e j <;> cases e <;> simp [hb] at h <;>
    simp only [P_true, P_false, v_true, v_false] <;> omega

/-- Ones in the prefix of length `k`. -/
def F (x : Word) : Nat → Int
  | 0 => 0
  | k + 1 => F x k + v (x k)

/-- Ones in the window `[i, i+n)`. -/
def W (x : Word) (i n : Nat) : Int := F x (i + n) - F x i

theorem factor_succ (x : Word) (i n : Nat) : factor x i (n + 1) = factor x i n ++ [x (i + n)] := by
  simp [factor, List.range_succ]

theorem factor_length (x : Word) (i n : Nat) : (factor x i n).length = n := by simp [factor]

theorem zeros_eq (x : Word) (i n : Nat) :
    ((factor x i n).count false : Int) = n - W x i n := by
  induction n with
  | zero => simp [factor, W]
  | succ n ih =>
    have h : F x (i + (n + 1)) = F x (i + n) + v (x (i + n)) := rfl
    rw [factor_succ, List.count_append]
    simp only [W] at *
    rw [h]
    cases hb : x (i + n) <;> simp [v] <;> omega

theorem ones_eq (x : Word) (i n : Nat) : ((factor x i n).count true : Int) = W x i n := by
  induction n with
  | zero => simp [factor, W]
  | succ n ih =>
    have h : F x (i + (n + 1)) = F x (i + n) + v (x (i + n)) := rfl
    rw [factor_succ, List.count_append]
    simp only [W] at *
    rw [h]
    cases hb : x (i + n) <;> simp [v] <;> omega

theorem slide (x : Word) (i n : Nat) : W x (i + 1) n = W x i n + v (x (i + n)) - v (x i) := by
  have h1 : F x (i + 1 + n) = F x (i + n) + v (x (i + n)) := by
    rw [show i + 1 + n = (i + n) + 1 by omega]; rfl
  have h2 : F x (i + 1) = F x i + v (x i) := rfl
  simp only [W]; omega

theorem perm_iff (x : Word) (i j n : Nat) : (factor x i n).Perm (factor x j n) ↔
    (factor x i n).count false = (factor x j n).count false := by
  constructor
  · intro h; exact h.count_eq false
  · intro h
    rw [List.perm_iff_count]
    have a := zeros_eq x i n
    have b := zeros_eq x j n
    have c := ones_eq x i n
    have d := ones_eq x j n
    intro e
    cases e <;> omega

/-! ## Part 3. The block law -/

/-- The pointwise form of the fixed-point property. -/
structure Fix (q : Nat) (x : Word) : Prop where
  hq : 16 ≤ q
  zero : x 0 = false
  law : ∀ i j, j < q → x (q * i + j) = one (x i) j

theorem fix_of_fixedPoint {q : Nat} {x : Word} (hq : 16 ≤ q) (h0 : x 0 = false)
    (h : FixedPoint q (image q) x) : Fix q x := by
  refine ⟨hq, h0, fun i j hj => ?_⟩
  have h1 := h.2 (i + 1)
  have h2 := h.2 i
  rw [factor_succ, List.flatMap_append, h2] at h1
  have h3 := congrArg (fun l => l[q * i + j]?) h1
  simp only at h3
  rw [List.getElem?_append_right (by rw [factor_length]; omega), factor_length] at h3
  have hlt : q * i + j < q * (i + 1) := by rw [Nat.mul_add]; omega
  rw [Nat.add_sub_cancel_left] at h3
  simp [factor, image, hj, hlt] at h3
  simpa [one] using h3.symm

section
variable {q : Nat} {x : Word} (hx : Fix q x)
include hx

theorem F_block (i : Nat) : ∀ j, j ≤ q → F x (q * i + j) = F x (q * i) + P (x i) j := by
  intro j
  induction j with
  | zero => intro _; cases x i <;> simp [P]
  | succ j ih =>
    intro hj
    have h : F x (q * i + (j + 1)) = F x (q * i + j) + v (x (q * i + j)) := rfl
    rw [h, ih (by omega), hx.law i j (by omega), P_succ]
    omega

theorem F_mul (i : Nat) : F x (q * i) = 2 * i + F x i := by
  induction i with
  | zero => simp [F]
  | succ i ih =>
    have h : F x (i + 1) = F x i + v (x i) := rfl
    have hq := hx.hq
    rw [Nat.mul_add, Nat.mul_one, F_block hx i q (Nat.le_refl _), ih, h]
    cases x i <;> simp only [P_true, P_false, v_true, v_false] <;> omega

theorem F_law (i j : Nat) (hj : j ≤ q) : F x (q * i + j) = 2 * i + F x i + P (x i) j := by
  rw [F_block hx i j hj, F_mul hx i]

/-- Every window weight occurs again arbitrarily far to the right. -/
theorem copy (t : Nat) : ∀ m m' j, x m = x m' → j < q ^ t → x (q ^ t * m + j) = x (q ^ t * m' + j) := by
  have hq := hx.hq
  induction t with
  | zero => intro m m' j h hj; simp at hj; subst hj; simpa using h
  | succ t ih =>
    intro m m' j h hj
    have hd := Nat.div_add_mod j q
    have hm := Nat.mod_lt j (show 0 < q by omega)
    have hlt : j / q < q ^ t := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.pow_succ, Nat.mul_comm] at hj; exact hj
    have e : ∀ k, q ^ (t + 1) * k + j = q * (q ^ t * k + j / q) + j % q := by
      intro k
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (q ^ t) q]
      omega
    rw [e, e, hx.law _ _ hm, hx.law _ _ hm, ih m m' _ h hlt]

theorem recur (i n K : Nat) : ∃ i', K ≤ i' ∧ W x i' n = W x i n := by
  have hq := hx.hq
  have hpow : i + n < q ^ (i + n) := Nat.lt_pow_self (by omega)
  have hz : x (q * K) = x 0 := by
    have h := hx.law K 0 (by omega)
    rw [hx.zero]
    have h2 : one (x K) 0 = false := by cases x K <;> rfl
    simpa [h2] using h
  refine ⟨q ^ (i + n) * (q * K) + i, ?_, ?_⟩
  · have h1 : 1 * K ≤ q * K := Nat.mul_le_mul_right K (by omega)
    have h2 : 1 * (q * K) ≤ q ^ (i + n) * (q * K) := Nat.mul_le_mul_right _ (by omega)
    omega
  · have key : ∀ k, k ≤ n → W x (q ^ (i + n) * (q * K) + i) k = W x i k := by
      intro k
      induction k with
      | zero => intro _; simp [W]
      | succ k ih =>
        intro hk
        have h := ih (by omega)
        have hc := copy hx (i + n) (q * K) 0 (i + k) hz (by omega)
        simp only [Nat.mul_zero, Nat.zero_add] at hc
        have e1 : F x (q ^ (i + n) * (q * K) + i + (k + 1)) =
          F x (q ^ (i + n) * (q * K) + i + k) + v (x (q ^ (i + n) * (q * K) + (i + k))) := by
            rw [← Nat.add_assoc (q ^ (i + n) * (q * K)) i k]; rfl
        have e2 : F x (i + (k + 1)) = F x (i + k) + v (x (i + k)) := rfl
        simp only [W] at *
        rw [e1, e2, hc]; omega
    exact key n (Nat.le_refl _)

end

/-! ## Part 4. Extrema and their change of scale -/

theorem climb (g : Nat → Int) (c : Int) (a : Nat) :
    ∀ b, a ≤ b → g a ≤ c → c < g b → ∃ i, g i ≤ c ∧ c < g (i + 1) := by
  intro b
  induction b with
  | zero => intro h1 h2 h3; have : a = 0 := by omega
            subst this; omega
  | succ b ih =>
    intro h1 h2 h3
    by_cases h : c < g b
    · by_cases h4 : a = b + 1
      · subst h4; omega
      · exact ih (by omega) h2 h
    · exact ⟨b, by omega, h3⟩

/-- `L` and `U` are the least and the greatest number of ones in a window of length `n`. -/
structure Rng (x : Word) (n : Nat) (L U : Int) : Prop where
  lo : ∀ i, L ≤ W x i n
  hi : ∀ i, W x i n ≤ U
  loA : ∃ i, W x i n = L
  hiA : ∃ i, W x i n = U

/-- In addition `B` and `A` are the least and the greatest number of ones over the windows
with `x[i] = x[i+n] = 1`, and such a window exists. -/
structure Ext (x : Word) (n : Nat) (L U A B : Int) : Prop extends Rng x n L U where
  lt : L < U
  r : ∀ i, x i = true → x (i + n) = true → B ≤ W x i n ∧ W x i n ≤ A
  rA : ∃ i, x i = true ∧ x (i + n) = true ∧ W x i n = A
  rB : ∃ i, x i = true ∧ x (i + n) = true ∧ W x i n = B

theorem Rng.c01 {q : Nat} {x : Word} (hx : Fix q x) {n : Nat} {L U : Int} (h : Rng x n L U)
    (c : Int) (h1 : L ≤ c) (h2 : c < U) :
    ∃ i, W x i n = c ∧ x i = false ∧ x (i + n) = true := by
  obtain ⟨a, ha⟩ := h.loA
  obtain ⟨b, hb⟩ := h.hiA
  obtain ⟨b', hb', hb2⟩ := recur hx b n a
  obtain ⟨i, hi1, hi2⟩ := climb (fun i => W x i n) c a b' hb'
    (by show W x a n ≤ c; omega) (by show c < W x b' n; omega)
  replace hi1 : W x i n ≤ c := hi1
  replace hi2 : c < W x (i + 1) n := hi2
  have hs := slide x i n
  refine ⟨i, ?_⟩
  cases h3 : x i <;> cases h4 : x (i + n) <;> simp only [h3, h4, v_true, v_false] at hs <;>
    first | omega | exact ⟨by omega, rfl, rfl⟩

theorem Rng.b01 {x : Word} {n : Nat} {L U : Int} (h : Rng x n L U) (i : Nat)
    (h1 : x i = false) (h2 : x (i + n) = true) : W x i n ≤ U - 1 := by
  have hs := slide x i n
  have := h.hi (i + 1)
  simp only [h1, h2, v_true, v_false] at hs
  omega

theorem Rng.b10 {x : Word} {n : Nat} {L U : Int} (h : Rng x n L U) (i : Nat)
    (h1 : x i = true) (h2 : x (i + n) = false) : L + 1 ≤ W x i n := by
  have hs := slide x i n
  have := h.lo (i + 1)
  simp only [h1, h2, v_true, v_false] at hs
  omega

section
variable {q : Nat} {x : Word} (hx : Fix q x)
include hx

/-- The weight of a window whose two cuts lie in the images of `x i` and `x (i+n)`. -/
theorem inner (i n j j' len : Nat) (hj : j < q) (hj' : j' < q)
    (hl : q * i + j + len = q * (i + n) + j') :
    W x (q * i + j) len = 2 * n + W x i n + P (x (i + n)) j' - P (x i) j := by
  have h1 := F_law hx i j (by omega)
  have h2 := F_law hx (i + n) j' (by omega)
  simp only [W]
  rw [hl, h1, h2]
  omega

/-- Every window of length `q n + s` is of the kind in `inner`, or it has the weight of a
parent window plus `2 n` and starts with a zero. -/
theorem decomp (n len : Nat) (s : Int) (hn : 0 < n) (hs1 : -2 ≤ s) (hs2 : s ≤ 3)
    (hl : (len : Int) = (q * n : Nat) + s) (I : Nat) :
    (∃ i j j' : Nat, j < q ∧ j' < q ∧ (j' : Int) = j + s ∧ I = q * i + j ∧
        I + len = q * (i + n) + j') ∨
    (∃ i, W x I len = 2 * n + W x i n ∧ x I = false) := by
  have hq := hx.hq
  have hd := Nat.div_add_mod I q
  have hm := Nat.mod_lt I (show 0 < q by omega)
  generalize I / q = i at hd
  generalize I % q = j at hd hm
  have hn1 : q * (i + n) = q * i + q * n := Nat.mul_add _ _ _
  have hqn : q * 1 ≤ q * n := Nat.mul_le_mul_left q hn
  by_cases c1 : (j : Int) + s < 0
  · right
    refine ⟨i, ?_, ?_⟩
    · have hn2 : q * (i + n - 1) + q = q * (i + n) := by
        have : i + n = (i + n - 1) + 1 := by omega
        rw [this, Nat.mul_add]; simp
      have h1 := F_law hx i j (by omega)
      have h2 := F_law hx (i + n - 1) (((q + j : Nat) : Int) + s).toNat (by omega)
      have h3 : F x (i + n) = F x (i + n - 1) + v (x (i + n - 1)) := by
        have : i + n = (i + n - 1) + 1 := by omega
        rw [this]; rfl
      rw [show q * (i + n - 1) + (((q + j : Nat) : Int) + s).toNat = I + len by omega] at h2
      rw [hd] at h1
      simp only [W]
      rw [h1, h2, h3]
      cases x i <;> cases x (i + n - 1) <;> simp only [P_true, P_false, v_true, v_false] <;> omega
    · rw [← hd, hx.law i j hm]
      have := one_iff (x i) j
      cases hb : one (x i) j
      · rfl
      · rw [hb] at this; simp at this; omega
  · by_cases c2 : (j : Int) + s < q
    · left
      exact ⟨i, j, ((j : Int) + s).toNat, hm, by omega, by omega, hd.symm, by omega⟩
    · right
      refine ⟨i + 1, ?_, ?_⟩
      · have hn2 : q * (i + n + 1) = q * (i + n) + q := by rw [Nat.mul_add]; simp
        have h1 := F_law hx i j (by omega)
        have h2 := F_law hx (i + n + 1) ((j : Int) + s - q).toNat (by omega)
        have h3 : F x (i + 1) = F x i + v (x i) := rfl
        rw [show q * (i + n + 1) + ((j : Int) + s - q).toNat = I + len by omega] at h2
        rw [hd] at h1
        simp only [W]
        rw [h1, h2, h3, show i + 1 + n = i + n + 1 by omega]
        cases x i <;> cases x (i + n + 1) <;> simp only [P_true, P_false, v_true, v_false] <;> omega
      · rw [← hd, hx.law i j hm]
        have := one_iff (x i) j
        cases hb : one (x i) j
        · rfl
        · rw [hb] at this; simp at this; omega

/-- The extrema at length `q n + s` for `s = -2, -1, 2, 3`. -/
theorem transfer {n : Nat} {L U A B : Int} (h : Ext x n L U A B) (hn : 0 < n) (len : Nat) (s : Int)
    (hs : s = -2 ∨ s = -1 ∨ s = 2 ∨ s = 3) (hl : (len : Int) = (q * n : Nat) + s) :
    Rng x len (2 * n + min (L - 1) (B + min s 0)) (2 * n + max (U + 1) (A + s)) := by
  have hq := hx.hq
  have hAB : L ≤ B ∧ A ≤ U := by
    obtain ⟨i, _, _, hi⟩ := h.rA
    obtain ⟨k, _, _, hk⟩ := h.rB
    exact ⟨hk ▸ h.lo k, hi ▸ h.hi i⟩
  have hlt := h.lt
  have bound : ∀ I, 2 * n + min (L - 1) (B + min s 0) ≤ W x I len ∧
      W x I len ≤ 2 * n + max (U + 1) (A + s) := by
    intro I
    rcases decomp hx n len s hn (by omega) (by omega) hl I with
      ⟨i, j, j', hj, hj', hjs, hI, hE⟩ | ⟨i, hw, _⟩
    · subst hI
      rw [inner hx i n j j' len hj hj' hE]
      have b1 := h.lo i
      have b2 := h.hi i
      have b3 := h.b01 i
      have b4 := h.b10 i
      have b5 := h.r i
      cases hi : x i <;> cases hi' : x (i + n) <;> simp only [hi, hi', P_true, P_false] at * <;>
        simp at b3 b4 b5 <;> rcases hs with hs | hs | hs | hs <;> subst hs <;> omega
    · have := h.lo i
      have := h.hi i
      omega
  have att : ∀ i (j j' : Nat), j < q → j' < q → (j' : Int) = j + s →
      W x (q * i + j) len = 2 * n + W x i n + P (x (i + n)) j' - P (x i) j := by
    intro i j j' hj hj' hjs
    apply inner hx i n j j' len hj hj'
    rw [Nat.mul_add]; omega
  refine ⟨fun I => (bound I).1, fun I => (bound I).2, ?_, ?_⟩
  · by_cases c : B + min s 0 < L - 1
    · -- only for `s = -2`
      obtain ⟨i, h1, h2, h3⟩ := h.rB
      refine ⟨q * i + 8, ?_⟩
      rw [att i 8 6 (by omega) (by omega) (by omega), h1, h2, h3]
      simp [P_true]; omega
    · obtain ⟨i, h1, h2, h3⟩ := h.c01 hx L (Int.le_refl _) h.lt
      refine ⟨q * i + 3, ?_⟩
      rw [att i 3 (3 + s).toNat (by omega) (by omega) (by omega), h1, h2, h3]
      simp only [P_true, P_false]; omega
  · by_cases c : U + 1 < A + s
    · obtain ⟨i, h1, h2, h3⟩ := h.rA
      refine ⟨q * i + 6, ?_⟩
      rw [att i 6 (6 + s).toNat (by omega) (by omega) (by omega), h1, h2, h3]
      simp only [P_true]; omega
    · obtain ⟨i, h1, h2, h3⟩ := h.c01 hx (U - 1) (by omega) (by omega)
      refine ⟨q * i + 11, ?_⟩
      rw [att i 11 (11 + s).toNat (by omega) (by omega) (by omega), h1, h2, h3]
      simp only [P_true, P_false]; omega

/-- For `s = -2, 2` the restricted extrema move by exactly `s`: only the pair of positions
6, 8 in the image of 1 is two places apart. -/
theorem transfer2 {n : Nat} {L U A B : Int} (h : Ext x n L U A B) (hn : 0 < n) (len : Nat) (s : Int)
    (hs : s = -2 ∨ s = 2) (hl : (len : Int) = (q * n : Nat) + s) :
    Ext x len (2 * n + min (L - 1) (B + min s 0)) (2 * n + max (U + 1) (A + s))
      (2 * n + A + s) (2 * n + B + s) := by
  have hq := hx.hq
  have hlt := h.lt
  have wit : ∀ i, x i = true → x (i + n) = true → ∃ I, x I = true ∧ x (I + len) = true ∧
      W x I len = 2 * n + W x i n + s := by
    intro i h1 h2
    have go : ∀ j j' : Nat, 6 ≤ j → j ≤ 8 → 6 ≤ j' → j' ≤ 8 → (j' : Int) = j + s →
        P true j' - P true j = s → ∃ I, x I = true ∧ x (I + len) = true ∧
          W x I len = 2 * n + W x i n + s := by
      intro j j' a b c d e f
      have hE : q * i + j + len = q * (i + n) + j' := by rw [Nat.mul_add]; omega
      refine ⟨q * i + j, ?_, ?_, ?_⟩
      · rw [hx.law i j (by omega), h1, one_iff]; exact Or.inl ⟨rfl, a, b⟩
      · rw [hE, hx.law _ j' (by omega), h2, one_iff]; exact Or.inl ⟨rfl, c, d⟩
      · rw [inner hx i n j j' len (by omega) (by omega) hE, h1, h2]; omega
    rcases hs with hs | hs
    · subst hs; exact go 8 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    · subst hs; exact go 6 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  refine ⟨transfer hx h hn len s (by omega) hl, by omega, ?_, ?_, ?_⟩
  · intro I hI1 hI2
    rcases decomp hx n len s hn (by omega) (by omega) hl I with
      ⟨i, j, j', hj, hj', hjs, hI, hE⟩ | ⟨i, _, hw⟩
    · subst hI
      rw [inner hx i n j j' len hj hj' hE]
      rw [hx.law i j hj, one_iff] at hI1
      rw [hE, hx.law _ j' hj', one_iff] at hI2
      have b5 := h.r i
      rcases hI1 with ⟨e1, a1, a2⟩ | ⟨e1, a1⟩ <;> rcases hI2 with ⟨e2, a3, a4⟩ | ⟨e2, a3⟩ <;>
        simp only [e1, e2, P_true, P_false] at * <;> simp at b5 <;> omega
    · rw [hw] at hI1; simp at hI1
  · obtain ⟨i, h1, h2, h3⟩ := h.rA
    obtain ⟨I, a, b, c⟩ := wit i h1 h2
    exact ⟨I, a, b, by omega⟩
  · obtain ⟨i, h1, h2, h3⟩ := h.rB
    obtain ⟨I, a, b, c⟩ := wit i h1 h2
    exact ⟨I, a, b, by omega⟩

/-- At length one. -/
theorem ext_one : Ext x 1 0 1 1 1 := by
  have hq := hx.hq
  have w : ∀ i, W x i 1 = v (x i) := by
    intro i
    have h : F x (i + 1) = F x i + v (x i) := rfl
    simp only [W]; omega
  have x2 : x 2 = true := by
    have h := hx.law 0 2 (by omega)
    rw [hx.zero] at h; simpa using h
  have x6 : x (q * 2 + 6) = true := by
    rw [hx.law 2 6 (by omega), x2]; rfl
  have x7 : x (q * 2 + 6 + 1) = true := by
    rw [show q * 2 + 6 + 1 = q * 2 + 7 by omega, hx.law 2 7 (by omega), x2]; rfl
  refine ⟨⟨?_, ?_, ⟨0, ?_⟩, ⟨2, ?_⟩⟩, by decide, ?_, ⟨_, x6, x7, ?_⟩, ⟨_, x6, x7, ?_⟩⟩
  · intro i; rw [w]; cases x i <;> decide
  · intro i; rw [w]; cases x i <;> decide
  · rw [w, hx.zero]; rfl
  · rw [w, x2]; rfl
  · intro i h _; rw [w, h]; decide
  · rw [w, x6]; rfl
  · rw [w, x6]; rfl

end

/-! ## Part 5. The three functions in terms of the extrema -/

theorem min_of_rng {x : Word} {n : Nat} {L U : Int} (h : Rng x n L U) {f : Nat → Nat}
    (hf : MinZeros x f) : (f n : Int) = n - U := by
  obtain ⟨⟨i, hi⟩, h2⟩ := hf n
  obtain ⟨k, hk⟩ := h.hiA
  have a := h2 k
  have b := zeros_eq x i n
  have c := zeros_eq x k n
  have d := h.hi i
  omega

theorem max_of_rng {x : Word} {n : Nat} {L U : Int} (h : Rng x n L U) {f : Nat → Nat}
    (hf : MaxZeros x f) : (f n : Int) = n - L := by
  obtain ⟨⟨i, hi⟩, h2⟩ := hf n
  obtain ⟨k, hk⟩ := h.loA
  have a := h2 k
  have b := zeros_eq x i n
  have c := zeros_eq x k n
  have d := h.lo i
  omega

/-- A duplicate-free list with exactly the members `a, ..., a+k-1` has length `k`. -/
theorem length_interval (a : Nat) : ∀ (k : Nat) (l : List Nat), l.Nodup →
    (∀ m, m ∈ l ↔ a ≤ m ∧ m < a + k) → l.length = k := by
  intro k
  induction k with
  | zero =>
    intro l _ h
    cases l with
    | nil => rfl
    | cons b t => have := (h b).1 (by simp); omega
  | succ k ih =>
    intro l hl h
    have hm : a + k ∈ l := (h _).2 (by omega)
    have h1 := ih (l.erase (a + k)) (hl.erase _) (by
      intro m
      rw [hl.mem_erase_iff, h]
      omega)
    rw [List.length_erase_of_mem hm] at h1
    have := List.length_pos_of_mem hm
    omega

theorem rho_of_rng {q : Nat} {x : Word} (hx : Fix q x) {n : Nat} {L U : Int} (h : Rng x n L U)
    {f : Nat → Nat} (hf : AbelianComplexity x f) : (f n : Int) = U - L + 1 := by
  obtain ⟨l, h1, h2, h3, h4⟩ := hf n
  obtain ⟨k0, hk0⟩ := h.loA
  obtain ⟨k1, hk1⟩ := h.hiA
  have z0 := zeros_eq x k0 n
  have z1 := zeros_eq x k1 n
  have hLU := h.lo k1
  have key := length_interval ((factor x k1 n).count false) (U - L + 1).toNat
    (l.map (List.count false)) (by
      rw [List.Nodup, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ h2
      intro u w hu hw hne heq
      obtain ⟨i, rfl⟩ := h3 u hu
      obtain ⟨j, rfl⟩ := h3 w hw
      exact hne ((perm_iff x i j n).2 heq)) (by
      intro m
      rw [List.mem_map]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨i, rfl⟩ := h3 u hu
        have a := zeros_eq x i n
        have b := h.lo i
        have c := h.hi i
        omega
      · intro hm
        have : ∃ i, W x i n = n - m := by
          by_cases c : (n : Int) - m = U
          · exact ⟨k1, by omega⟩
          · obtain ⟨i, hi, _⟩ := h.c01 hx (n - m) (by omega) (by omega)
            exact ⟨i, hi⟩
        obtain ⟨i, hi⟩ := this
        obtain ⟨u, hu, hp⟩ := h4 i
        refine ⟨u, hu, ?_⟩
        have a := zeros_eq x i n
        have b := hp.count_eq false
        omega)
  rw [List.length_map, h1] at key
  omega

/-! ## Part 6. The deficits and the thresholds -/

/-- The deficits `D = U - A` and `E = B - L` at length `n`. -/
def St (x : Word) (n : Nat) (D E : Int) : Prop :=
  0 < n ∧ ∃ L U A B, Ext x n L U A B ∧ U - A = D ∧ B - L = E

theorem St.nonneg {x : Word} {n : Nat} {D E : Int} (h : St x n D E) : 0 ≤ D ∧ 0 ≤ E := by
  obtain ⟨_, L, U, A, B, h, rfl, rfl⟩ := h
  obtain ⟨i, _, _, hi⟩ := h.rA
  obtain ⟨k, _, _, hk⟩ := h.rB
  have := h.lo k
  have := h.hi i
  omega

section
variable {q : Nat} {x : Word} (hx : Fix q x)
include hx

theorem mul_large {n : Nat} (hn : 0 < n) : 16 ≤ q * n := by
  have h1 : q * 1 ≤ q * n := Nat.mul_le_mul_left q hn
  have := hx.hq
  omega

theorem stepM {n : Nat} {D E : Int} (h : St x n D E) :
    St x (q * n - 2) (D + 3) (max 0 (E - 1)) := by
  obtain ⟨hn, L, U, A, B, h, rfl, rfl⟩ := h
  have hl := mul_large hx hn
  have hn' := St.nonneg ⟨hn, L, U, A, B, h, rfl, rfl⟩
  exact ⟨by omega, _, _, _, _, transfer2 hx h hn (q * n - 2) (-2) (by omega) (by omega),
    by omega, by omega⟩

theorem stepR {n : Nat} {D E : Int} (h : St x n D E) :
    St x (q * n + 2) (max 0 (D - 1)) (E + 3) := by
  obtain ⟨hn, L, U, A, B, h, rfl, rfl⟩ := h
  have hn' := St.nonneg ⟨hn, L, U, A, B, h, rfl, rfl⟩
  exact ⟨by omega, _, _, _, _, transfer2 hx h hn (q * n + 2) 2 (by omega) (by omega),
    by omega, by omega⟩

variable {zm zM rho : Nat → Nat} (h1 : MinZeros x zm) (h2 : MaxZeros x zM)
  (h3 : AbelianComplexity x rho)
include h1 h2 h3

theorem diffM {n : Nat} {D E : Int} (h : St x n D E) :
    diff zm (q * n - 2) = 1 ∧ diff zM (q * n - 2) = (if E = 0 then 0 else 1) ∧
      diff rho (q * n - 2) = (if E = 0 then -1 else 0) := by
  have hn' := h.nonneg
  obtain ⟨hn, L, U, A, B, h, rfl, rfl⟩ := h
  have hl := mul_large hx hn
  have a := transfer hx h hn (q * n - 2) (-2) (by omega) (by omega)
  have b := transfer hx h hn (q * n - 2 + 1) (-1) (by omega) (by omega)
  have a1 := min_of_rng a h1
  have a2 := max_of_rng a h2
  have a3 := rho_of_rng hx a h3
  have b1 := min_of_rng b h1
  have b2 := max_of_rng b h2
  have b3 := rho_of_rng hx b h3
  simp only [diff]
  omega

theorem diffR {n : Nat} {D E : Int} (h : St x n D E) :
    diff zm (q * n + 2) = (if D ≤ 1 then 0 else 1) ∧ diff zM (q * n + 2) = 1 ∧
      diff rho (q * n + 2) = (if D ≤ 1 then 1 else 0) := by
  have hn' := h.nonneg
  obtain ⟨hn, L, U, A, B, h, rfl, rfl⟩ := h
  have a := transfer hx h hn (q * n + 2) 2 (by omega) (by omega)
  have b := transfer hx h hn (q * n + 2 + 1) 3 (by omega) (by omega)
  have a1 := min_of_rng a h1
  have a2 := max_of_rng a h2
  have a3 := rho_of_rng hx a h3
  have b1 := min_of_rng b h1
  have b2 := max_of_rng b h2
  have b3 := rho_of_rng hx b h3
  simp only [diff]
  omega

omit h1 h2 h3 in
theorem st_M (a : Nat) : St x (iter (fun n => q * n - 2) (a + 1) 1) (3 * (a + 1)) 0 := by
  induction a with
  | zero => exact stepM hx ⟨by decide, _, _, _, _, ext_one hx, rfl, rfl⟩
  | succ a ih =>
    have h := stepM hx ih
    rw [show ((a + 1 : Nat) : Int) + 1 = a + 1 + 1 by omega]
    rw [show (3 : Int) * (a + 1 + 1) = 3 * (a + 1) + 3 by omega]
    exact h

omit h1 h2 h3 in
theorem st_R (a : Nat) : St x (iter (fun n => q * n + 2) a 1) 0 (3 * a + 1) := by
  induction a with
  | zero => exact ⟨Nat.one_pos, _, _, _, _, ext_one hx, rfl, rfl⟩
  | succ a ih =>
    have h := stepR hx ih
    rw [show (3 : Int) * ((a + 1 : Nat) : Int) + 1 = 3 * a + 1 + 3 by omega]
    exact h

omit h1 h2 h3 in
theorem st_MR (a b : Nat) : St x (N q (a + 1) b) (max 0 (3 * (a + 1) - b)) (3 * b) := by
  induction b with
  | zero =>
    have h := st_M hx a
    rw [show max (0 : Int) (3 * (a + 1) - (0 : Nat)) = 3 * (a + 1) by omega]
    exact h
  | succ b ih =>
    have h := stepR hx ih
    rw [show max (0 : Int) (3 * (a + 1) - ((b + 1 : Nat) : Int)) =
      max 0 (max 0 (3 * (a + 1) - (b : Int)) - 1) by omega,
      show (3 : Int) * ((b + 1 : Nat) : Int) = 3 * b + 3 by omega]
    exact h

omit h1 h2 h3 in
theorem st_RM (a b : Nat) : St x (H q a b) (3 * b) (max 0 (3 * a + 1 - b)) := by
  induction b with
  | zero =>
    have h := st_R hx a
    rw [show max (0 : Int) (3 * a + 1 - (0 : Nat)) = 3 * a + 1 by omega]
    exact h
  | succ b ih =>
    have h := stepM hx ih
    rw [show max (0 : Int) (3 * a + 1 - ((b + 1 : Nat) : Int)) =
      max 0 (max 0 (3 * a + 1 - (b : Int)) - 1) by omega,
      show (3 : Int) * ((b + 1 : Nat) : Int) = 3 * b + 3 by omega]
    exact h

/-- The differences at `N(a,b)`, for all `a, b ≥ 1`. -/
theorem at_N (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    diff zm (N q a b) = (if 3 * a ≤ b then 0 else 1) ∧ diff zM (N q a b) = 1 ∧
      diff rho (N q a b) = (if 3 * a ≤ b then 1 else 0) := by
  obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have h := diffR hx h1 h2 h3 (st_MR hx a b)
  have e : N q (a + 1) (b + 1) = q * N q (a + 1) b + 2 := rfl
  rw [e]
  omega

/-- The differences at `H(a,b)`, for all `a, b ≥ 1`. -/
theorem at_H (a b : Nat) (_ha : 1 ≤ a) (hb : 1 ≤ b) :
    diff zm (H q a b) = 1 ∧ diff zM (H q a b) = (if 3 * a + 2 ≤ b then 0 else 1) ∧
      diff rho (H q a b) = (if 3 * a + 2 ≤ b then -1 else 0) := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have h := diffM hx h1 h2 h3 (st_RM hx a b)
  have e : H q a (b + 1) = q * H q a b - 2 := rfl
  rw [e]
  omega

end

/-! ## Part 7. No finite automaton and no finitely generated module of sections -/

/-- A sequence with finitely many values repeats. -/
theorem pigeon : ∀ (K : Nat) (g : Nat → Nat), (∀ i, g i < K) → ∃ i j, i < j ∧ g i = g j := by
  intro K
  induction K with
  | zero => intro g h; exact absurd (h 0) (by omega)
  | succ K ih =>
    intro g h
    by_cases c : ∃ i, g i = K
    · obtain ⟨i, hi⟩ := c
      by_cases d : ∃ j, i < j ∧ g j = K
      · obtain ⟨j, hj, hj2⟩ := d
        exact ⟨i, j, hj, by omega⟩
      · obtain ⟨a, b, hab, he⟩ := ih (fun k => g (i + 1 + k)) (by
          intro k
          have h1 := h (i + 1 + k)
          have h2 : g (i + 1 + k) ≠ K := fun e => d ⟨_, by omega, e⟩
          show g (i + 1 + k) < K
          omega)
        exact ⟨i + 1 + a, i + 1 + b, by omega, he⟩
    · exact ih g (by
        intro k
        have h1 := h k
        have h2 : g k ≠ K := fun e => c ⟨_, e⟩
        omega)

theorem digits_append (q n d : Nat) (hq : 2 ≤ q) (hn : 0 < n) (hd : d < q) :
    digits q (q * n + d) = digits q n ++ [d] := by
  have h1 : q * 1 ≤ q * n := Nat.mul_le_mul_left q hn
  rw [digits, dif_pos ⟨hq, by omega⟩, Nat.mul_add_div (by omega), Nat.mul_add_mod,
    Nat.mod_eq_of_lt hd, Nat.div_eq_of_lt hd, Nat.add_zero]

/-- Reading `t` more digits acts on the states by a map that depends on those digits only. -/
theorem run_section (q : Nat) (hq : 2 ≤ q) {s : Nat} (start : Fin s) (step : Fin s → Nat → Fin s)
    (t : Nat) : ∀ r, r < q ^ t → ∃ G : Fin s → Fin s, ∀ p, 0 < p →
      (digits q (q ^ t * p + r)).foldl step start = G ((digits q p).foldl step start) := by
  induction t with
  | zero =>
    intro r hr
    refine ⟨id, fun p _ => ?_⟩
    simp at hr; subst hr; simp
  | succ t ih =>
    intro r hr
    have hm := Nat.mod_lt r (show 0 < q by omega)
    have hlt : r / q < q ^ t := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.pow_succ, Nat.mul_comm] at hr; exact hr
    obtain ⟨G, hG⟩ := ih (r / q) hlt
    refine ⟨fun z => step (G z) (r % q), fun p hp => ?_⟩
    have e : q ^ (t + 1) * p + r = q * (q ^ t * p + r / q) + r % q := by
      have hd := Nat.div_add_mod r q
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (q ^ t) q]
      omega
    have hpos : 0 < q ^ t * p := Nat.mul_pos (Nat.pow_pos (by omega)) hp
    rw [e, digits_append q _ _ hq (Nat.add_pos_left hpos _) hm, List.foldl_append, hG p hp]
    rfl

/-- If the sections `r j`, `j = 0, 1, ...`, separate the numbers `p 0, p 1, ...` in a triangular
pattern, no finite automaton computes `f`. -/
theorem not_automatic (q : Nat) (hq : 2 ≤ q) (f : Nat → Int) (p t r : Nat → Nat) (c0 c1 : Int)
    (hc : c0 ≠ c1) (hp : ∀ a, 0 < p a) (hr : ∀ j, r j < q ^ t j)
    (hf : ∀ a j, f (q ^ t j * p a + r j) = if a ≤ j then c1 else c0) : ¬ Automatic q f := by
  rintro ⟨s, start, step, out, h⟩
  obtain ⟨a, b, hab, he⟩ := pigeon s (fun a => ((digits q (p a)).foldl step start).val)
    (fun a => Fin.isLt _)
  have he' := Fin.eq_of_val_eq he
  obtain ⟨G, hG⟩ := run_section q hq start step (t a) (r a) (hr a)
  have h1 := h (q ^ t a * p a + r a)
  have h2 := h (q ^ t a * p b + r a)
  rw [hG _ (hp _), hf] at h1 h2
  rw [he', if_pos (Nat.le_refl a)] at h1
  rw [if_neg (by omega)] at h2
  exact hc (h2.trans h1.symm)

/-- The parities of `e 0, ..., e (m-1)` in one number. -/
def code (e : Nat → Int) : Nat → Nat
  | 0 => 0
  | m + 1 => 2 * code e m + (e m % 2).toNat

theorem code_lt (e : Nat → Int) (m : Nat) : code e m < 2 ^ m := by
  induction m with
  | zero => simp [code]
  | succ m ih => simp only [code, Nat.pow_succ]; omega

theorem parity_sum (e e' : Nat → Int) (g : Nat → Int) (m : Nat) (h : code e m = code e' m) :
    sumTo m (fun i => e i * g i) % 2 = sumTo m (fun i => e' i * g i) % 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [code] at h
    have h1 := ih (by omega)
    have h2 : e m % 2 = e' m % 2 := by omega
    have h3 : (e m * g m) % 2 = (e' m * g m) % 2 := by
      rw [Int.mul_emod, h2, ← Int.mul_emod]
    simp only [sumTo]
    omega

theorem sum_sub (c c' : Nat → Int) (g : Nat → Int) (m : Nat) :
    sumTo m (fun i => c i * g i) - sumTo m (fun i => c' i * g i) =
      sumTo m (fun i => (c i - c' i) * g i) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumTo]; rw [← ih, Int.sub_mul]; omega

/-- The same triangular pattern in the differences of `f`, modulo 2, excludes regularity. -/
theorem not_regular (q : Nat) (f : Nat → Int) (p t r : Nat → Nat) (c0 c1 : Int)
    (hc : (c1 - c0) % 2 = 1) (hr : ∀ j, r j + 1 < q ^ t j)
    (hf : ∀ a j, f (q ^ t j * p a + r j + 1) - f (q ^ t j * p a + r j) =
      if a ≤ j then c1 else c0) : ¬ Regular q f := by
  rintro ⟨m, g, h⟩
  have h' : ∀ j, ∃ e : Nat → Int, ∀ n,
      f (q ^ t j * n + r j + 1) - f (q ^ t j * n + r j) = sumTo m (fun i => e i * g i n) := by
    intro j
    obtain ⟨c, h1⟩ := h (t j) (r j + 1) (hr j)
    obtain ⟨c', h2⟩ := h (t j) (r j) (by have := hr j; omega)
    refine ⟨fun i => c i - c' i, fun n => ?_⟩
    rw [Nat.add_assoc, h1, h2, sum_sub c c' (fun i => g i n)]
  obtain ⟨e, he⟩ := Classical.axiomOfChoice h'
  obtain ⟨a, b, hab, hcode⟩ := pigeon (2 ^ m) (fun j => code (e j) m) (fun j => code_lt _ _)
  have h1 := parity_sum (e a) (e b) (fun i => g i (p b)) m hcode
  rw [← he a (p b), ← he b (p b), hf, hf, if_neg (by omega), if_pos (Nat.le_refl b)] at h1
  omega

/-! ### The two families as sections -/

/-- The number whose base-`q` digits are `b` twos. -/
def rN (q : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => q * rN q b + 2

/-- The number whose base-`q` digits are `b` times `q-3` and then `q-2`. -/
def rH (q : Nat) : Nat → Nat
  | 0 => q - 2
  | b + 1 => q * rH q b - 2

theorem rN_eq (q p b : Nat) : iter (fun n => q * n + 2) b p = q ^ b * p + rN q b := by
  induction b with
  | zero => simp [iter, rN]
  | succ b ih =>
    simp only [iter, rN]
    rw [ih, Nat.mul_add, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (q ^ b) q]
    omega

theorem rN_lt (q b : Nat) (hq : 16 ≤ q) : rN q (b + 1) + 1 < q ^ (b + 1) := by
  have key : ∀ b, rN q b + 1 ≤ q ^ b → rN q (b + 1) + 1 < q ^ (b + 1) := by
    intro b h
    have h1 := Nat.mul_le_mul_left q h
    rw [Nat.mul_add] at h1
    rw [Nat.pow_succ, Nat.mul_comm (q ^ b) q]
    simp only [rN]
    omega
  induction b with
  | zero => exact key 0 (by simp [rN])
  | succ b ih => exact key _ (by omega)

theorem rH_pos (q b : Nat) (hq : 16 ≤ q) : 1 ≤ rH q b := by
  induction b with
  | zero => simp only [rH]; omega
  | succ b ih =>
    have h1 := Nat.mul_le_mul_left q ih
    simp only [rH]; omega

theorem rH_lt (q b : Nat) (hq : 16 ≤ q) : rH q b + 1 < q ^ (b + 1) := by
  induction b with
  | zero => simp only [rH]; simp; omega
  | succ b ih =>
    have h1 := Nat.mul_le_mul_left q (Nat.le_of_lt ih)
    rw [Nat.mul_add] at h1
    rw [Nat.pow_succ, Nat.mul_comm (q ^ (b + 1)) q]
    simp only [rH]
    omega

theorem rH_eq (q u b : Nat) (hq : 16 ≤ q) :
    iter (fun n => q * n - 2) (b + 1) (u + 1) = q ^ (b + 1) * u + rH q b := by
  induction b with
  | zero => simp only [iter, rH]; rw [Nat.mul_add]; simp; omega
  | succ b ih =>
    have h1 := Nat.mul_le_mul_left q (rH_pos q b hq)
    have e : iter (fun n => q * n - 2) (b + 1 + 1) (u + 1) =
      q * iter (fun n => q * n - 2) (b + 1) (u + 1) - 2 := rfl
    rw [e, ih, Nat.mul_add, ← Nat.mul_assoc, Nat.pow_succ q (b + 1), Nat.mul_comm (q ^ (b + 1)) q]
    simp only [rH]
    omega

theorem iterM_pos (q : Nat) (hq : 16 ≤ q) (a : Nat) : 0 < iter (fun n => q * n - 2) a 1 := by
  induction a with
  | zero => exact Nat.one_pos
  | succ a ih =>
    have h1 := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ih)
    simp only [iter]; omega

theorem iterR_large (q : Nat) (a : Nat) : 2 ≤ iter (fun n => q * n + 2) (a + 1) 1 := by
  simp only [iter]; omega

/-! ## Part 8. The final statements -/

/-- **Main theorem.** Let `q ≥ 16`, let `x` be the fixed point starting with 0 of the morphism
`0 ↦ image q false`, `1 ↦ image q true`, and let `zm`, `zM`, `rho` be the least and the greatest
number of zeros in a factor of given length and the abelian complexity of `x`. None of the three
differences is `q`-automatic and none of the three functions is `q`-regular. -/
theorem main_theorem (q : Nat) (hq : 16 ≤ q) (x : Word) (h0 : x 0 = false)
    (hx : FixedPoint q (image q) x) (zm zM rho : Nat → Nat)
    (h1 : MinZeros x zm) (h2 : MaxZeros x zM) (h3 : AbelianComplexity x rho) :
    ¬ Automatic q (diff zm) ∧ ¬ Automatic q (diff zM) ∧ ¬ Automatic q (diff rho) ∧
      ¬ Regular q (fun n => zm n) ∧ ¬ Regular q (fun n => zM n) ∧
      ¬ Regular q (fun n => rho n) := by
  have fx := fix_of_fixedPoint hq h0 hx
  -- the prefixes of the two families, and the numbers of steps after them
  let pN := fun a => iter (fun n => q * n - 2) (a + 1) 1
  let pH := fun a => iter (fun n => q * n + 2) (a + 1) 1 - 1
  have eN : ∀ a j, q ^ (3 * j + 2 + 1) * pN a + rN q (3 * j + 2 + 1) = N q (a + 1) (3 * j + 3) :=
    fun a j => (rN_eq q _ _).symm
  have eH : ∀ a j, q ^ (3 * j + 4 + 1) * pH a + rH q (3 * j + 4) = H q (a + 1) (3 * j + 5) := by
    intro a j
    have h := iterR_large q a
    rw [← rH_eq q _ _ hq]
    show iter _ _ (iter (fun n => q * n + 2) (a + 1) 1 - 1 + 1) = _
    rw [Nat.sub_add_cancel (by omega)]
    rfl
  have posN : ∀ a, 0 < pN a := fun a => iterM_pos q hq _
  have posH : ∀ a, 0 < pH a := fun a => by
    have h := iterR_large q a
    show 0 < iter (fun n => q * n + 2) (a + 1) 1 - 1
    omega
  have vN := fun a j => at_N fx h1 h2 h3 (a + 1) (3 * j + 3) (by omega) (by omega)
  have vH := fun a j => at_H fx h1 h2 h3 (a + 1) (3 * j + 5) (by omega) (by omega)
  have cN : ∀ a j : Nat, (3 * (a + 1) ≤ 3 * j + 3) = (a ≤ j) :=
    fun a j => propext (by omega)
  have cH : ∀ a j : Nat, (3 * (a + 1) + 2 ≤ 3 * j + 5) = (a ≤ j) :=
    fun a j => propext (by omega)
  simp only [cN] at vN
  simp only [cH] at vH
  have rN' := fun j => rN_lt q (3 * j + 2) hq
  have rH' := fun j => rH_lt q (3 * j + 4) hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_automatic q (by omega) _ pN _ _ 1 0 (by decide) posN
      (fun j => Nat.lt_of_succ_lt (rN' j)) (fun a j => by rw [eN]; exact (vN a j).1)
  · exact not_automatic q (by omega) _ pH _ _ 1 0 (by decide) posH
      (fun j => Nat.lt_of_succ_lt (rH' j)) (fun a j => by rw [eH]; exact (vH a j).2.1)
  · exact not_automatic q (by omega) _ pN _ _ 0 1 (by decide) posN
      (fun j => Nat.lt_of_succ_lt (rN' j)) (fun a j => by rw [eN]; exact (vN a j).2.2)
  · exact not_regular q _ pN _ _ 1 0 (by decide) rN'
      (fun a j => by rw [eN]; exact (vN a j).1)
  · exact not_regular q _ pH _ _ 1 0 (by decide) rH'
      (fun a j => by rw [eH]; exact (vH a j).2.1)
  · exact not_regular q _ pN _ _ 0 1 (by decide) rN'
      (fun a j => by rw [eN]; exact (vN a j).2.2)

/-- The word, computed from the base-`q` digits of the index. -/
def word (q : Nat) : Word := fun n =>
  if _h : 2 ≤ q ∧ 0 < n then one (word q (n / q)) (n % q) else false
termination_by n => n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem factor_add (x : Word) (i m n : Nat) :
    factor x i (m + n) = factor x i m ++ factor x (i + m) n := by
  induction n with
  | zero => simp [factor]
  | succ n ih => rw [← Nat.add_assoc, factor_succ, ih, factor_succ, List.append_assoc, Nat.add_assoc]

/-- The fixed point of the main theorem exists. -/
theorem fixed_point_exists (q : Nat) (hq : 16 ≤ q) :
    ∃ x : Word, x 0 = false ∧ FixedPoint q (image q) x := by
  have h0 : word q 0 = false := by rw [word]; simp
  have law : ∀ i j, j < q → word q (q * i + j) = one (word q i) j := by
    intro i j hj
    by_cases c : 0 < q * i + j
    · rw [word, dif_pos ⟨by omega, c⟩, Nat.mul_add_div (by omega), Nat.mul_add_mod,
        Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.add_zero]
    · have hj0 : j = 0 := by omega
      have hi0 : i = 0 := by
        cases i with
        | zero => rfl
        | succ i => rw [Nat.mul_add] at c; omega
      subst hj0; subst hi0
      rw [Nat.mul_zero, Nat.add_zero, h0]; rfl
  refine ⟨word q, h0, fun e => by simp [image], fun n => ?_⟩
  induction n with
  | zero => simp [factor]
  | succ n ih =>
    rw [factor_succ, List.flatMap_append, ih, Nat.mul_add, Nat.mul_one, factor_add]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add, factor, image]
    apply List.map_congr_left
    intro j hj
    rw [law n j (List.mem_range.1 hj)]; rfl

theorem exists_min (S : Nat → Prop) : ∀ n, S n → ∃ m, S m ∧ ∀ k, S k → m ≤ k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases c : ∃ k, k < n ∧ S k
    · obtain ⟨k, hk, hs⟩ := c
      exact ih k hk hs
    · exact ⟨n, h, fun k hk => Nat.le_of_not_lt fun hlt => c ⟨k, hlt, hk⟩⟩

/-- For every infinite binary word the three functions exist. -/
theorem counts_exist (x : Word) :
    ∃ zm zM rho, MinZeros x zm ∧ MaxZeros x zM ∧ AbelianComplexity x rho := by
  have le : ∀ i n, (factor x i n).count false ≤ n := by
    intro i n
    have h := List.count_le_length (a := false) (l := factor x i n)
    rw [factor_length] at h; exact h
  have a : ∀ n, ∃ m, (∃ i, (factor x i n).count false = m) ∧
      ∀ i, m ≤ (factor x i n).count false := by
    intro n
    obtain ⟨m, h1, h2⟩ := exists_min (fun m => ∃ i, (factor x i n).count false = m) _ ⟨0, rfl⟩
    exact ⟨m, h1, fun i => h2 _ ⟨i, rfl⟩⟩
  have b : ∀ n, ∃ m, (∃ i, (factor x i n).count false = m) ∧
      ∀ i, (factor x i n).count false ≤ m := by
    intro n
    obtain ⟨m, ⟨i, hi⟩, h2⟩ :=
      exists_min (fun m => ∃ i, n - (factor x i n).count false = m) _ ⟨0, rfl⟩
    refine ⟨_, ⟨i, rfl⟩, fun k => ?_⟩
    have h3 := h2 _ ⟨k, rfl⟩
    have h4 := le i n
    have h5 := le k n
    omega
  have c : ∀ n, ∃ r, ∃ l : List (List Bool), l.length = r ∧
      l.Pairwise (fun u w => ¬ u.Perm w) ∧ (∀ u ∈ l, ∃ i, u = factor x i n) ∧
      ∀ i, ∃ u ∈ l, (factor x i n).Perm u := by
    intro n
    have key : ∀ k, ∃ l : List (List Bool), l.Pairwise (fun u w => ¬ u.Perm w) ∧
        (∀ u ∈ l, u.count false < k ∧ ∃ i, u = factor x i n) ∧
        ∀ i, (factor x i n).count false < k → ∃ u ∈ l, (factor x i n).Perm u := by
      intro k
      induction k with
      | zero => exact ⟨[], List.Pairwise.nil, by simp, fun i h => absurd h (by omega)⟩
      | succ k ih =>
        obtain ⟨l, h1, h2, h3⟩ := ih
        by_cases c : ∃ i, (factor x i n).count false = k
        · obtain ⟨i, hi⟩ := c
          refine ⟨factor x i n :: l, List.pairwise_cons.2 ⟨?_, h1⟩, ?_, ?_⟩
          · intro u hu hp
            have := (h2 u hu).1
            have := hp.count_eq false
            omega
          · intro u hu
            rcases List.mem_cons.1 hu with hu | hu
            · subst hu; exact ⟨by omega, i, rfl⟩
            · exact ⟨by have := (h2 u hu).1; omega, (h2 u hu).2⟩
          · intro j hj
            by_cases d : (factor x j n).count false = k
            · exact ⟨_, List.mem_cons_self .., (perm_iff x j i n).2 (by omega)⟩
            · obtain ⟨u, hu, hp⟩ := h3 j (by omega)
              exact ⟨u, List.mem_cons_of_mem _ hu, hp⟩
        · refine ⟨l, h1, fun u hu => ⟨by have := (h2 u hu).1; omega, (h2 u hu).2⟩, ?_⟩
          intro j hj
          exact h3 j (by
            have : (factor x j n).count false ≠ k := fun e => c ⟨j, e⟩
            omega)
    obtain ⟨l, h1, h2, h3⟩ := key (n + 1)
    exact ⟨_, l, rfl, h1, fun u hu => (h2 u hu).2, fun i => h3 i (by have := le i n; omega)⟩
  obtain ⟨zm, h1⟩ := Classical.axiomOfChoice a
  obtain ⟨zM, h2⟩ := Classical.axiomOfChoice b
  obtain ⟨rho, h3⟩ := Classical.axiomOfChoice c
  exact ⟨zm, zM, rho, h1, h2, h3⟩

/-- For every `q ≥ 16` the hypotheses of the conjecture are satisfied by an example for which
all three conclusions are false. -/
theorem counterexample (q : Nat) (hq : 16 ≤ q) :
    ∃ x zm zM rho, Setting q (image q) x zm zM rho ∧
      ¬ Automatic q (diff zm) ∧ ¬ Automatic q (diff zM) ∧ ¬ Automatic q (diff rho) := by
  obtain ⟨x, h0, hx⟩ := fixed_point_exists q hq
  obtain ⟨zm, zM, rho, h1, h2, h3⟩ := counts_exist x
  have h := main_theorem q hq x h0 hx zm zM rho h1 h2 h3
  have fx := fix_of_fixedPoint hq h0 hx
  have x2 : x 2 = true := by
    have h := fx.law 0 2 (by omega)
    rw [h0] at h; simpa using h
  exact ⟨x, zm, zM, rho, ⟨by omega, hx, h0, ⟨2, x2⟩, h1, h2, h3⟩, h.1, h.2.1, h.2.2.1⟩

/-- **Each of the three parts of Conjecture 10 is false.** -/
theorem conjecture10_false : ¬ Conjecture10_min ∧ ¬ Conjecture10_max ∧ ¬ Conjecture10_rho := by
  obtain ⟨x, zm, zM, rho, hs, h1, h2, h3⟩ := counterexample 16 (Nat.le_refl _)
  exact ⟨fun h => h1 (h _ _ _ _ _ _ hs), fun h => h2 (h _ _ _ _ _ _ hs),
    fun h => h3 (h _ _ _ _ _ _ hs)⟩

/-! ## Part 9. The thresholds, and checks of the definitions -/

/-- **Where the differences change**, for all `a, b ≥ 1`. At `N q a b` the triple of differences
is `(1, 1, 0)` as long as `b < 3 a` and `(0, 1, 1)` from `b = 3 a` on. At `H q a b` it is
`(1, 1, 0)` as long as `b < 3 a + 2` and `(1, 0, -1)` from `b = 3 a + 2` on. -/
theorem thresholds (q : Nat) (hq : 16 ≤ q) (x : Word) (h0 : x 0 = false)
    (hx : FixedPoint q (image q) x) (zm zM rho : Nat → Nat)
    (h1 : MinZeros x zm) (h2 : MaxZeros x zM) (h3 : AbelianComplexity x rho)
    (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (diff zm (N q a b) = (if 3 * a ≤ b then 0 else 1) ∧ diff zM (N q a b) = 1 ∧
      diff rho (N q a b) = (if 3 * a ≤ b then 1 else 0)) ∧
    (diff zm (H q a b) = 1 ∧ diff zM (H q a b) = (if 3 * a + 2 ≤ b then 0 else 1) ∧
      diff rho (H q a b) = (if 3 * a + 2 ≤ b then -1 else 0)) :=
  have fx := fix_of_fixedPoint hq h0 hx
  ⟨at_N fx h1 h2 h3 a b ha hb, at_H fx h1 h2 h3 a b ha hb⟩

/-- There is only one fixed point starting with 0. -/
theorem fixed_point_unique (q : Nat) (hq : 16 ≤ q) (x y : Word) (hx0 : x 0 = false)
    (hy0 : y 0 = false) (hx : FixedPoint q (image q) x) (hy : FixedPoint q (image q) y) :
    x = y := by
  have fx := fix_of_fixedPoint hq hx0 hx
  have fy := fix_of_fixedPoint hq hy0 hy
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases c : n = 0
    · subst c; rw [hx0, hy0]
    · have hd := Nat.div_add_mod n q
      have hm := Nat.mod_lt n (show 0 < q by omega)
      have h := ih (n / q) (Nat.div_lt_self (by omega) (by omega))
      rw [← hd, fx.law _ _ hm, fy.law _ _ hm, h]

/-- The zero counts of the two images are `q - 2` and `q - 3`. Their difference is 1, the case
left open in the cited paper. -/
theorem image_zeros (q : Nat) (hq : 16 ≤ q) :
    (image q false).count false = q - 2 ∧ (image q true).count false = q - 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 16 + k := ⟨q - 16, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have h := ih (by omega)
    have e : ∀ e, image (16 + (k + 1)) e = image (16 + k) e ++ [one e (16 + k)] := by
      intro e
      simp [image, one, ← Nat.add_assoc, List.range_succ]
    have o : ∀ e, one e (16 + k) = false := by
      intro e
      cases hb : one e (16 + k)
      · rfl
      · rw [one_iff] at hb; omega
    rw [e, e, o, o, List.count_append, List.count_append, h.1, h.2]
    simp; omega

/-- For `q = 16` the images are the two blocks printed in the paper. -/
theorem image_16 :
    (image 16 false).map Bool.toNat = [0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0] ∧
    (image 16 true).map Bool.toNat = [0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,0] := by decide

/-- `digits q n` are digits, do not start with 0 unless `n = 0`, and have the value `n`. -/
theorem digits_spec (q : Nat) (hq : 2 ≤ q) (n : Nat) :
    (∀ d ∈ digits q n, d < q) ∧ (0 < n → (digits q n).head? ≠ some 0) ∧ digits q n ≠ [] ∧
      (digits q n).foldl (fun v d => q * v + d) 0 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    by_cases c : 2 ≤ q ∧ q ≤ n
    · have hpos : 0 < n / q := Nat.div_pos c.2 (by omega)
      obtain ⟨h1, h2, h3, h4⟩ := ih (n / q) (Nat.div_lt_self (by omega) (by omega))
      rw [dif_pos c]
      refine ⟨?_, ?_, by simp, ?_⟩
      · intro d hd
        rcases List.mem_append.1 hd with hd | hd
        · exact h1 d hd
        · rw [List.mem_singleton.1 hd]; exact Nat.mod_lt _ (by omega)
      · intro _
        have h5 := h2 hpos
        cases hl : digits q (n / q) with
        | nil => exact absurd hl h3
        | cons d l => rw [hl] at h5; simpa using h5
      · rw [List.foldl_append, h4]; exact Nat.div_add_mod n q
    · rw [dif_neg c]
      refine ⟨?_, ?_, by simp, by simp⟩
      · intro d hd; rw [List.mem_singleton.1 hd]; omega
      · intro h; simp; omega

/-- `Automatic` is satisfied by a nonconstant sequence, for example the last digit. -/
theorem automatic_last_digit (q : Nat) (hq : 2 ≤ q) : Automatic q (fun n => ((n % q : Nat) : Int)) := by
  refine ⟨q, ⟨0, by omega⟩, fun _ d => ⟨d % q, Nat.mod_lt _ (by omega)⟩, fun z => (z.val : Int), ?_⟩
  intro n
  rw [digits]
  by_cases c : 2 ≤ q ∧ q ≤ n
  · rw [dif_pos c, List.foldl_append]; simp
  · rw [dif_neg c]; simp

/-- `Regular` is satisfied by an unbounded sequence, for example `n ↦ n`. -/
theorem regular_id (q : Nat) : Regular q (fun n => (n : Int)) := by
  refine ⟨2, fun i n => if i = 0 then (n : Int) else 1, fun k r _ => ?_⟩
  refine ⟨fun i => if i = 0 then ((q ^ k : Nat) : Int) else r, fun n => ?_⟩
  simp [sumTo]

end AbelianConjecture

#print axioms AbelianConjecture.main_theorem
#print axioms AbelianConjecture.fixed_point_exists
#print axioms AbelianConjecture.fixed_point_unique
#print axioms AbelianConjecture.counts_exist
#print axioms AbelianConjecture.counterexample
#print axioms AbelianConjecture.conjecture10_false
#print axioms AbelianConjecture.thresholds
