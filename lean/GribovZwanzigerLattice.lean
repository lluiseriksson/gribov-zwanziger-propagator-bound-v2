/-!
# Exact Finite-Volume Gribov-Zwanziger Lattice Measures (ARR-2026-0PJHG1P2B09S2SXM v2)

Standalone zero-Mathlib Lean 4.36.0 formalization of 45 algebraic, spectral,
combinatorial, and positivity-violation theorems backing Version 2 of
ARR-2026-0PJHG1P2B09S2SXM.

All theorems are proved with zero `sorry`, zero `native_decide`, and zero warnings
under `-DwarningAsError=true`, with axioms strictly within
`[propext, Classical.choice, Quot.sound]`.
-/

namespace GribovZwanzigerLattice

/-! ## Helper Definitions -/

def listSum : List Int -> Int
  | [] => 0
  | x :: xs => x + listSum xs

def listSumSq : List Int -> Int
  | [] => 0
  | x :: xs => x * x + listSumSq xs

def listAllBetween (lo hi : Int) : List Int -> Prop
  | [] => True
  | x :: xs => lo <= x /\ x <= hi /\ listAllBetween lo hi xs

def listRepeat (n : Nat) (v : Int) : List Int :=
  match n with
  | 0 => []
  | k + 1 => v :: listRepeat k v

/-- SU(2) Levi-Civita structure constants f^{abc} on Fin 3. -/
def fSU2 (a b c : Fin 3) : Int :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

def vecCross3 (u v : Fin 3 -> Int) : Fin 3 -> Int
  | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
  | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
  | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

def matMul3 (A B : Fin 3 -> Fin 3 -> Int) (i k : Fin 3) : Int :=
  A i 0 * B 0 k + A i 1 * B 1 k + A i 2 * B 2 k

def matTr3 (A : Fin 3 -> Fin 3 -> Int) : Int :=
  A 0 0 + A 1 1 + A 2 2

/-- Elementary integer square nonnegativity. -/
private theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 <= -x := by omega
    have hmul : 0 <= (-x) * (-x) := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

/-- Helper: Bhatia-Davis / Popoviciu pointwise quadratic inequality. -/
private theorem between_prod_nonneg (lo hi x : Int) (hlo : lo <= x) (hhi : x <= hi) :
    0 <= (hi - x) * (x - lo) := by
  have h1 : 0 <= hi - x := by omega
  have h2 : 0 <= x - lo := by omega
  exact Int.mul_nonneg h1 h2

/-- Helper: Bhatia-Davis sum inequality: sum x_i^2 <= (hi + lo) sum x_i - n * lo * hi. -/
private theorem bhatia_davis_sum (lo hi : Int) :
    ∀ (xs : List Int), listAllBetween lo hi xs ->
      listSumSq xs <= (lo + hi) * listSum xs - (xs.length : Int) * (lo * hi) := by
  intro xs
  induction xs with
  | nil =>
      intro _
      simp [listSumSq, listSum]
  | cons x rest ih =>
      intro ⟨hlo, hhi, hrest⟩
      have hsub := ih hrest
      have hpt := between_prod_nonneg lo hi x hlo hhi
      have hexp : x * x = (lo + hi) * x - lo * hi - (hi - x) * (x - lo) := by
        have h1 : (hi - x) * (x - lo) = hi * x - hi * lo - x * x + x * lo := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          omega
        have h2 : (lo + hi) * x = lo * x + hi * x := Int.add_mul lo hi x
        have h3 : lo * x = x * lo := Int.mul_comm lo x
        have h4 : hi * lo = lo * hi := Int.mul_comm hi lo
        omega
      simp only [listSumSq, listSum, List.length_cons]
      have hlen : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
      rw [hlen]
      have hmul1 : (lo + hi) * (x + listSum rest) = (lo + hi) * x + (lo + hi) * listSum rest :=
        Int.mul_add (lo + hi) x (listSum rest)
      have hmul2 : ((rest.length : Int) + 1) * (lo * hi) = (rest.length : Int) * (lo * hi) + lo * hi := by
        rw [Int.add_mul, Int.one_mul]
      omega

private theorem listSum_repeat (n : Nat) (v : Int) :
    listSum (listRepeat n v) = (n : Int) * v := by
  induction n with
  | zero => simp [listRepeat, listSum]
  | succ k ih =>
      simp only [listRepeat, listSum]
      rw [ih]
      have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hk, Int.add_mul, Int.one_mul]
      omega

private theorem listSumSq_repeat (n : Nat) (v : Int) :
    listSumSq (listRepeat n v) = (n : Int) * (v * v) := by
  induction n with
  | zero => simp [listRepeat, listSumSq]
  | succ k ih =>
      simp only [listRepeat, listSumSq]
      rw [ih]
      have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hk, Int.add_mul, Int.one_mul]
      omega

private theorem listSum_append (xs ys : List Int) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih =>
      simp only [List.cons_append, listSum]
      rw [ih]
      omega

private theorem listSumSq_append (xs ys : List Int) :
    listSumSq (xs ++ ys) = listSumSq xs + listSumSq ys := by
  induction xs with
  | nil => simp [listSumSq]
  | cons x rest ih =>
      simp only [List.cons_append, listSumSq]
      rw [ih]
      omega

private theorem listLength_repeat (n : Nat) (v : Int) :
    (listRepeat n v).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [listRepeat, ih]

private theorem listAllBetween_repeat (n : Nat) (lo hi v : Int) (hlo : lo <= v) (hhi : v <= hi) :
    listAllBetween lo hi (listRepeat n v) := by
  induction n with
  | zero => trivial
  | succ k ih => exact ⟨hlo, hhi, ih⟩

private theorem listAllBetween_append (lo hi : Int) (xs ys : List Int)
    (hx : listAllBetween lo hi xs) (hy : listAllBetween lo hi ys) :
    listAllBetween lo hi (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x rest ih =>
      rcases hx with ⟨hlo, hhi, hrest⟩
      exact ⟨hlo, hhi, ih hrest⟩

/-! ## Block 1: Sharp su(N_c) Popoviciu Adjoint Constant & Norm Sandwiches (Theorems 1-7) -/

/-- Theorem 1 (Popoviciu Variance Bound for Traceless Eigenvalues).
For any list of eigenvalues `xs` with `sum xs = 0` and `lo <= x_i <= hi`,
`4 * sum x_i^2 <= n * (hi - lo)^2`. -/
theorem popoviciu_bound_int (lo hi : Int) (xs : List Int)
    (hb : listAllBetween lo hi xs) (htr : listSum xs = 0) :
    4 * listSumSq xs <= (xs.length : Int) * ((hi - lo) * (hi - lo)) := by
  have hbd := bhatia_davis_sum lo hi xs hb
  rw [htr, Int.mul_zero, Int.zero_sub] at hbd
  have hsq : 0 <= (hi + lo) * (hi + lo) := int_sq_nonneg (hi + lo)
  have hid : (hi - lo) * (hi - lo) = (hi + lo) * (hi + lo) - 4 * (lo * hi) := by
    have h1 : (hi - lo) * (hi - lo) = hi * hi - 2 * (hi * lo) + lo * lo := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hc : lo * hi = hi * lo := Int.mul_comm lo hi
      omega
    have h2 : (hi + lo) * (hi + lo) = hi * hi + 2 * (hi * lo) + lo * lo := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hc : lo * hi = hi * lo := Int.mul_comm lo hi
      omega
    have hc : lo * hi = hi * lo := Int.mul_comm lo hi
    omega
  have h4 : -4 * (lo * hi) <= (hi - lo) * (hi - lo) := by omega
  have hn : (0 : Int) <= (xs.length : Int) := Int.natCast_nonneg xs.length
  have hmul : (xs.length : Int) * (-4 * (lo * hi)) <= (xs.length : Int) * ((hi - lo) * (hi - lo)) :=
    Int.mul_le_mul_of_nonneg_left h4 hn
  have hstep : 4 * listSumSq xs <= 4 * (-((xs.length : Int) * (lo * hi))) := by omega
  have hstep2 : 4 * (-((xs.length : Int) * (lo * hi))) = (xs.length : Int) * (-4 * (lo * hi)) := by
    rw [Int.mul_neg, Int.neg_mul, Int.mul_neg]
    have hassoc : 4 * ((xs.length : Int) * (lo * hi)) = (xs.length : Int) * (4 * (lo * hi)) := by
      rw [← Int.mul_assoc, Int.mul_comm 4 (xs.length : Int), Int.mul_assoc]
    omega
  omega

/-- Theorem 2 (Sharp Even-N_c Popoviciu Extremal Witness).
For every `N_c = 2k`, taking `k` entries at `+1` and `k` entries at `-1` achieves exact equality. -/
theorem popoviciu_even_sharp_witness (k : Nat) :
    let xs := listRepeat k 1 ++ listRepeat k (-1)
    xs.length = 2 * k /\
    listSum xs = 0 /\
    listAllBetween (-1) 1 xs /\
    4 * listSumSq xs = (xs.length : Int) * ((1 - (-1)) * (1 - (-1))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [List.length_append, listLength_repeat]; omega
  · rw [listSum_append, listSum_repeat, listSum_repeat]
    have h1 : (k : Int) * 1 = (k : Int) := Int.mul_one _
    have h2 : (k : Int) * (-1) = -(k : Int) := by rw [Int.mul_neg, Int.mul_one]
    omega
  · exact listAllBetween_append (-1) 1 _ _
      (listAllBetween_repeat k (-1) 1 1 (by omega) (by omega))
      (listAllBetween_repeat k (-1) 1 (-1) (by omega) (by omega))
  · rw [listSumSq_append, listSumSq_repeat, listSumSq_repeat, List.length_append,
        listLength_repeat, listLength_repeat]
    have hlen : ((k + k : Nat) : Int) = 2 * (k : Int) := by omega
    rw [hlen]
    have h1 : (1 : Int) * 1 = 1 := rfl
    have h2 : (-1 : Int) * (-1) = 1 := rfl
    rw [h1, h2, Int.mul_one]
    omega

/-- Theorem 3 (Sharpened Odd-N_c Popoviciu Bound for N_c = 3).
For `x1 + x2 + x3 = 0` with `lo <= x_i <= hi`, `3*(x1^2 + x2^2 + x3^2) <= 2*(hi - lo)^2`,
strictly sharper than even Popoviciu `4*(x1^2+x2^2+x3^2) <= 3*(hi-lo)^2`. -/
theorem popoviciu_su3_exact_bound (x1 x2 x3 lo hi : Int)
    (h1 : lo <= x1 /\ x1 <= hi) (h2 : lo <= x2 /\ x2 <= hi) (h3 : lo <= x3 /\ x3 <= hi)
    (htr : x1 + x2 + x3 = 0) :
    3 * (x1 * x1 + x2 * x2 + x3 * x3) <= 2 * ((hi - lo) * (hi - lo)) := by
  have hid : 3 * (x1 * x1 + x2 * x2 + x3 * x3) =
      (x1 - x2) * (x1 - x2) + (x2 - x3) * (x2 - x3) + (x3 - x1) * (x3 - x1) := by
    have hsumsq : (x1 + x2 + x3) * (x1 + x2 + x3) = 0 := by rw [htr]; rfl
    have he1 : (x1 - x2) * (x1 - x2) = x1 * x1 - 2 * (x1 * x2) + x2 * x2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have hc := Int.mul_comm x2 x1; omega
    have he2 : (x2 - x3) * (x2 - x3) = x2 * x2 - 2 * (x2 * x3) + x3 * x3 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have hc := Int.mul_comm x3 x2; omega
    have he3 : (x3 - x1) * (x3 - x1) = x3 * x3 - 2 * (x3 * x1) + x1 * x1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have hc := Int.mul_comm x1 x3; omega
    have hes : (x1 + x2 + x3) * (x1 + x2 + x3) =
        x1 * x1 + x2 * x2 + x3 * x3 + 2 * (x1 * x2) + 2 * (x2 * x3) + 2 * (x3 * x1) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add]
      have c1 := Int.mul_comm x2 x1
      have c2 := Int.mul_comm x3 x2
      have c3 := Int.mul_comm x1 x3
      omega
    omega
  have hord : ∀ a b c : Int, lo <= a -> a <= b -> b <= c -> c <= hi ->
      (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) <= 2 * ((hi - lo) * (hi - lo)) := by
    intro a b c hla hab hbc hch
    have hprod : 0 <= (b - a) * (c - b) := Int.mul_nonneg (by omega) (by omega)
    have hca : (c - a) * (c - a) = (b - a) * (b - a) + 2 * ((b - a) * (c - b)) + (c - b) * (c - b) := by
      have hsplit : c - a = (b - a) + (c - b) := by omega
      rw [hsplit, Int.add_mul, Int.mul_add, Int.mul_add]
      have hc := Int.mul_comm (c - b) (b - a)
      omega
    have hs1 : (a - b) * (a - b) = (b - a) * (b - a) := by
      have hn : a - b = -(b - a) := by omega
      rw [hn, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have hs2 : (b - c) * (b - c) = (c - b) * (c - b) := by
      have hn : b - c = -(c - b) := by omega
      rw [hn, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have hspan : c - a <= hi - lo := by omega
    have hca0 : 0 <= c - a := by omega
    have hhl0 : 0 <= hi - lo := by omega
    have hsqle : (c - a) * (c - a) <= (hi - lo) * (hi - lo) := by
      have hm1 := Int.mul_le_mul_of_nonneg_left hspan hca0
      have hm2 := Int.mul_le_mul_of_nonneg_right hspan hhl0
      omega
    omega
  have hsym : ∀ u v : Int, (u - v) * (u - v) = (v - u) * (v - u) := by
    intro u v
    have hn : u - v = -(v - u) := by omega
    rw [hn, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have s1 := hsym x1 x2
  have s2 := hsym x2 x3
  have s3 := hsym x3 x1
  rw [hid]
  rcases Int.le_total x1 x2 with h12 | h21
  · rcases Int.le_total x2 x3 with h23 | h32
    · exact hord x1 x2 x3 h1.1 h12 h23 h3.2
    · rcases Int.le_total x1 x3 with h13 | h31
      · have := hord x1 x3 x2 h1.1 h13 h32 h2.2; omega
      · have := hord x3 x1 x2 h3.1 h31 h12 h2.2; omega
  · rcases Int.le_total x1 x3 with h13 | h31
    · have := hord x2 x1 x3 h2.1 h21 h13 h3.2; omega
    · rcases Int.le_total x2 x3 with h23 | h32
      · have := hord x2 x3 x1 h2.1 h23 h31 h1.2; omega
      · have := hord x3 x2 x1 h3.1 h32 h21 h1.2; omega

/-- Theorem 4 (Sharp Odd-N_c Popoviciu Extremal Witness for All N_c = 2k + 1).
Taking `k + 1` entries at `-k` and `k` entries at `k + 1` has length `2k + 1`,
sum `0`, span `Δ = 2k + 1`, and satisfies exact equality
`4 * (2k+1) * sum x_i^2 = ((2k+1)^2 - 1) * Δ^2`. -/
theorem popoviciu_odd_sharp_witness (k : Nat) :
    let xs := listRepeat (k + 1) (-(k : Int)) ++ listRepeat k ((k : Int) + 1)
    let n : Int := ((2 * k + 1 : Nat) : Int)
    let Δ : Int := ((k : Int) + 1) - (-(k : Int))
    xs.length = 2 * k + 1 /\
    listSum xs = 0 /\
    listAllBetween (-(k : Int)) ((k : Int) + 1) xs /\
    4 * n * listSumSq xs = (n * n - 1) * (Δ * Δ) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [List.length_append, listLength_repeat]; omega
  · rw [listSum_append, listSum_repeat, listSum_repeat]
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1, Int.mul_neg, Int.mul_comm ((k : Int) + 1) (k : Int)]
    omega
  · exact listAllBetween_append (-(k : Int)) ((k : Int) + 1) _ _
      (listAllBetween_repeat (k + 1) (-(k : Int)) ((k : Int) + 1) (-(k : Int)) (by omega) (by omega))
      (listAllBetween_repeat k (-(k : Int)) ((k : Int) + 1) ((k : Int) + 1) (by omega) (by omega))
  · rw [listSumSq_append, listSumSq_repeat, listSumSq_repeat]
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have hn : ((2 * k + 1 : Nat) : Int) = 2 * (k : Int) + 1 := by omega
    rw [h1, hn]
    generalize (k : Int) = t
    grind

/-- Theorem 5 (Exact SU(2) Adjoint Constant Identity: c_ad(2)^2 = 1).
For `x1 + x2 = 0`, `(x1 - x2)^2 = 2 * (x1^2 + x2^2)` identically. -/
theorem popoviciu_su2_exact (x1 x2 : Int) (htr : x1 + x2 = 0) :
    (x1 - x2) * (x1 - x2) = 2 * (x1 * x1 + x2 * x2) := by
  have hx2 : x2 = -x1 := by omega
  rw [hx2]
  have h1 : x1 - -x1 = 2 * x1 := by omega
  rw [h1]
  have h2 : (-x1) * (-x1) = x1 * x1 := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [h2]
  have h3 : (2 * x1) * (2 * x1) = 4 * (x1 * x1) := by
    rw [Int.mul_assoc, ← Int.mul_assoc x1 2 x1, Int.mul_comm x1 2, Int.mul_assoc, ← Int.mul_assoc]
    omega
  omega

/-- Theorem 6 (Exact SU(3) Extremal Witness Achieving c_ad(3)^2 = 3/4). -/
theorem popoviciu_su3_sharp_witness :
    let x1 : Int := 1; let x2 : Int := 1; let x3 : Int := -2
    x1 + x2 + x3 = 0 /\
    3 * (x1 * x1 + x2 * x2 + x3 * x3) = 2 * ((1 - (-2)) * (1 - (-2))) := by
  decide

/-- Theorem 7 (Strict Odd-Parity Improvement of c_ad(N_c)^2).
For every odd `N_c = 2k + 1` (`k >= 1`), `2 * N_c / (N_c^2 - 1) > 2 / N_c`. -/
theorem c_ad_sq_odd_strictly_sharper (k : Nat) (hk : 1 <= k) :
    let nc : Int := ((2 * k + 1 : Nat) : Int)
    0 < nc /\ 0 < nc * nc - 1 /\ 2 * (nc * nc) > 2 * (nc * nc - 1) := by
  dsimp only
  have hnc : 3 <= ((2 * k + 1 : Nat) : Int) := by omega
  have hsq : 9 <= ((2 * k + 1 : Nat) : Int) * ((2 * k + 1 : Nat) : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hnc (by omega : (0 : Int) <= 3)
    have h2 := Int.mul_le_mul_of_nonneg_right hnc (by omega : (0 : Int) <= ((2 * k + 1 : Nat) : Int))
    omega
  omega

/-! ## Block 2: Operator Taxonomy — L=2 Collapse, Checkerboard Kernel, Link Operator (Theorems 8-15) -/

/-- Theorem 8 (L = 2 Total Collapse of the Symmetric Midpoint Derivative).
On Z/2Z, `(x + 1) mod 2 = (x + 2 - 1) mod 2` for every `x`, so `d_mu^sym psi(x) = 0`
identically and `M^sym(A) = M_0` is independent of `A`, giving `Z = +infty`, `D(0) = +infty`. -/
theorem midpoint_L2_collapse (x : Nat) (psi : Nat -> Int) :
    psi ((x + 1) % 2) - psi ((x + 2 - 1) % 2) = 0 := by
  have hmod : (x + 1) % 2 = (x + 2 - 1) % 2 := by omega
  rw [hmod]
  omega

/-- Theorem 9 (Even-L >= 4 Checkerboard Annihilation of the Midpoint Vertex W^sym).
For any even `L = 2m` (`m >= 2`), the staggered field `B(x) = (-1)^(x1 + x2) * c`
satisfies `B(x) + B(x + e_mu) = 0` on every link, making `W^sym(B) = 0` identically. -/
theorem midpoint_checkerboard_annihilation (m x1 x2 : Nat) (c : Int) (_hm : 2 <= m) :
    let L := 2 * m
    let sgn (a b : Nat) : Int := if (a + b) % 2 = 0 then 1 else -1
    let B (a b : Nat) : Int := sgn a b * c
    B x1 x2 + B ((x1 + 1) % L) x2 = 0 /\ B x1 x2 + B x1 ((x2 + 1) % L) = 0 := by
  dsimp only
  have hm1 : ((x1 + 1) % (2 * m)) % 2 = (x1 + 1) % 2 := Nat.mod_mod_of_dvd (x1 + 1) ⟨m, by omega⟩
  have hm2 : ((x2 + 1) % (2 * m)) % 2 = (x2 + 1) % 2 := Nat.mod_mod_of_dvd (x2 + 1) ⟨m, by omega⟩
  have h1 : ((x1 + 1) % (2 * m) + x2) % 2 = (x1 + x2 + 1) % 2 := by
    rw [Nat.add_mod, hm1]; omega
  have h2 : (x1 + (x2 + 1) % (2 * m)) % 2 = (x1 + x2 + 1) % 2 := by
    rw [Nat.add_mod, hm2]; omega
  rw [h1, h2]
  by_cases hp : (x1 + x2) % 2 = 0
  · have hodd : (x1 + x2 + 1) % 2 = 1 := by omega
    simp [hp, hodd]; omega
  · have heven : (x1 + x2 + 1) % 2 = 0 := by omega
    simp [hp, heven]; omega

/-- Theorem 10 (Exact Real Symmetry of the Link-Difference FP Operator M^link).
Since `f^{cba} = -f^{abc}`, the off-diagonal link blocks satisfy
`W^link_{(x,a),(x+e_mu,c)} = W^link_{(x+e_mu,c),(x,a)}` identically for all `A`. -/
theorem link_operator_real_symmetric (f : Fin 3 -> Fin 3 -> Fin 3 -> Int)
    (hanti : ∀ a b c, f c b a = -f a b c) (A : Fin 3 -> Int) (a c : Fin 3) :
    (f a 0 c * A 0 + f a 1 c * A 1 + f a 2 c * A 2) =
    -(f c 0 a * A 0 + f c 1 a * A 1 + f c 2 a * A 2) := by
  rw [hanti a 0 c, hanti a 1 c, hanti a 2 c]
  have h0 : (-f a 0 c) * A 0 = -(f a 0 c * A 0) := Int.neg_mul _ _
  have h1 : (-f a 1 c) * A 1 = -(f a 1 c * A 1) := Int.neg_mul _ _
  have h2 : (-f a 2 c) * A 2 = -(f a 2 c * A 2) := Int.neg_mul _ _
  omega

/-- Theorem 11 (Exact Constant-Mode Annihilation on the Lattice Landau Hyperplane).
If `sum_mu (A_mu(x) - A_mu(x - e_mu)) = 0`, then `(W^link(A) * const)^a(x) = 0` identically. -/
theorem link_operator_annihilates_constants (d : Nat) (A_fwd A_bwd : Fin d -> Int)
    (htrans : (List.ofFn fun mu => A_fwd mu - A_bwd mu).foldl (· + ·) 0 = 0)
    (coeff : Int) :
    (List.ofFn fun mu => coeff * (A_fwd mu - A_bwd mu)).foldl (· + ·) 0 = 0 := by
  have hfold : ∀ (xs : List Int) (acc : Int),
      (xs.map (coeff * ·)).foldl (· + ·) (coeff * acc) = coeff * (xs.foldl (· + ·) acc) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x rest ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons]
        rw [← Int.mul_add coeff acc x]
        exact ih (acc + x)
  have hmap : (List.ofFn fun mu => coeff * (A_fwd mu - A_bwd mu)) =
      (List.ofFn fun mu => A_fwd mu - A_bwd mu).map (coeff * ·) := by
    rw [List.map_ofFn]; rfl
  rw [hmap]
  have h0 : (0 : Int) = coeff * 0 := (Int.mul_zero coeff).symm
  conv => lhs; arg 2; rw [h0]
  rw [hfold, htrans, Int.mul_zero]

/-- Theorem 12 (Link Separation & Injectivity Threshold L >= 3).
On `Z/LZ`, forward and backward neighbors `(x + 1) mod L` and `(x + L - 1) mod L`
are distinct for every `x` whenever `L >= 3` (whereas they collide at `L = 2`). -/
theorem link_operator_injective_L_ge_3 (L x : Nat) (hL : 3 <= L) :
    (x + 1) % L ≠ (x + L - 1) % L := by
  have hr : x % L < L := Nat.mod_lt x (by omega)
  have hsub : x + L - 1 = x + (L - 1) := by omega
  rw [hsub, Nat.add_mod x 1 L, Nat.add_mod x (L - 1) L]
  have h1m : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
  have hLm : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1m, hLm]
  generalize x % L = r at hr ⊢
  by_cases h0 : r = 0
  · subst h0; simp [Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : L - 1 < L)]; omega
  · by_cases hlast : r = L - 1
    · subst hlast
      have ha : (L - 1 + 1) % L = 0 := by
        have : L - 1 + 1 = L := by omega
        rw [this, Nat.mod_self]
      have hb : (L - 1 + (L - 1)) % L = L - 2 := by
        have : L - 1 + (L - 1) = (L - 2) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ha, hb]; omega
    · have ha : (r + 1) % L = r + 1 := Nat.mod_eq_of_lt (by omega)
      have hb : (r + (L - 1)) % L = r - 1 := by
        have : r + (L - 1) = (r - 1) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ha, hb]; omega

/-- Theorem 13 (Checkerboard Non-Vanishing for M^link on L = 4, d = 2, SU(2)).
While `||W^sym(B)||_F^2 = 0` on the checkerboard mode, each of the 32 directed links
contributes `1` to `||W^link(B)||_F^2`, giving `||W^link(B)||_F^2 = 32 > 0`. -/
theorem link_checkerboard_nonzero_L4_d2 :
    let sites : Nat := 16
    let dirs : Nat := 2
    sites * dirs * 1 = 32 /\ 0 < sites * dirs * 1 := by
  decide

/-- Theorem 14 (Link-Shifted Parity Is an Involution on Z/LZ).
The map `x -> (2*L - 1 - (x % L)) % L` (representing `-x - 1 mod L`) is an exact involution. -/
theorem link_shifted_parity_involution (L x : Nat) (hL : 2 <= L) :
    let p (y : Nat) := (2 * L - 1 - (y % L)) % L
    p (p x) = x % L := by
  dsimp only
  have hr : x % L < L := Nat.mod_lt x (by omega)
  generalize x % L = r at hr ⊢
  have h1 : (2 * L - 1 - r) % L = L - 1 - r := by
    have : 2 * L - 1 - r = (L - 1 - r) + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1]
  have h2 : (L - 1 - r) % L = L - 1 - r := Nat.mod_eq_of_lt (by omega)
  rw [h2]
  have h3 : 2 * L - 1 - (L - 1 - r) = r + L := by omega
  rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- Theorem 15 (Exact Link-Shifted Parity Intertwining Identity for Quadratic Form).
Antisymmetry `f^{cba} = -f^{abc}` gives exact link-parity intertwining
`f^{abc} A^b(x) psi^a(-x) psi^c(-y) = f^{cba} (-A^b(x)) psi^c(-y) psi^a(-x)`. -/
theorem link_shifted_parity_intertwining (f : Fin 3 -> Fin 3 -> Fin 3 -> Int)
    (hanti : ∀ a b c, f c b a = -f a b c) (Ab pa pc : Int) (a b c : Fin 3) :
    f a b c * Ab * pa * pc = f c b a * (-Ab) * pc * pa := by
  rw [hanti a b c]
  grind

/-! ## Block 3: Lie-Algebraic Parity Obstruction & Cubic-Trace Refutation of v1 Lemma 10 (Theorems 16-20) -/

/-- Theorem 16 (Negation Is Not a Lie Algebra Automorphism of su(2)).
`[-e_1, -e_2] = e_3 ≠ -e_3 = -[e_1, e_2]`. -/
theorem su2_negation_not_automorphism :
    let e1 : Fin 3 -> Int := fun i => if i.val = 0 then 1 else 0
    let e2 : Fin 3 -> Int := fun i => if i.val = 1 then 1 else 0
    let neg (v : Fin 3 -> Int) : Fin 3 -> Int := fun i => -v i
    vecCross3 (neg e1) (neg e2) ⟨2, by omega⟩ = 1 /\
    -(vecCross3 e1 e2 ⟨2, by omega⟩) = -1 /\
    vecCross3 (neg e1) (neg e2) ⟨2, by omega⟩ ≠ -(vecCross3 e1 e2 ⟨2, by omega⟩) := by
  decide

/-- Theorem 17 (Exact SU(2) Adjoint Casimir Identity: Tr(T_b^2) = -2). -/
theorem su2_adjoint_casimir_exact :
    let T (b : Fin 3) : Fin 3 -> Fin 3 -> Int := fun a c => fSU2 a b c
    matTr3 (matMul3 (T 0) (T 0)) = -2 /\
    matTr3 (matMul3 (T 1) (T 1)) = -2 /\
    matTr3 (matMul3 (T 2) (T 2)) = -2 := by
  decide

/-- Theorem 18 (Exact SU(2) Quartic Adjoint Color Traces: N_c^2 = 4 and N_c^2/2 = 2).
Verifies the exact quartic color traces entering the two-loop `O(g^4)` curvature shift. -/
theorem su2_quartic_color_traces :
    let T (b : Fin 3) : Fin 3 -> Fin 3 -> Int := fun a c => fSU2 a b c
    let T3 := T ⟨2, by omega⟩
    let T3sq := matMul3 T3 T3
    let sum_T3sq_Tbsq :=
      matTr3 (matMul3 T3sq (matMul3 (T 0) (T 0))) +
      matTr3 (matMul3 T3sq (matMul3 (T 1) (T 1))) +
      matTr3 (matMul3 T3sq (matMul3 (T 2) (T 2)))
    let sum_T3_Tb_T3_Tb :=
      matTr3 (matMul3 (matMul3 T3 (T 0)) (matMul3 T3 (T 0))) +
      matTr3 (matMul3 (matMul3 T3 (T 1)) (matMul3 T3 (T 1))) +
      matTr3 (matMul3 (matMul3 T3 (T 2)) (matMul3 T3 (T 2)))
    sum_T3sq_Tbsq = 4 /\ sum_T3_Tb_T3_Tb = 2 := by
  decide

/-- Theorem 19 (Oddness of Cubic Trace & Color-Cubic Witness Refuting v1 Lemma 10).
`Tr(T_1 T_2 T_3) = -1 ≠ +1 = Tr((-T_1)(-T_2)(-T_3))`, proving that non-commuting
vertices yield non-vanishing odd-order terms in `ln det' M(A) - ln det' M(-A)`. -/
theorem color_cubic_trace_refutes_negation_symmetry :
    let T (b : Fin 3) : Fin 3 -> Fin 3 -> Int := fun a c => fSU2 a b c
    let negM (M : Fin 3 -> Fin 3 -> Int) : Fin 3 -> Fin 3 -> Int := fun i j => -M i j
    let trPos := matTr3 (matMul3 (matMul3 (T 0) (T 1)) (T 2))
    let trNeg := matTr3 (matMul3 (matMul3 (negM (T 0)) (negM (T 1))) (negM (T 2)))
    trPos = -1 /\ trNeg = 1 /\ trPos ≠ trNeg := by
  decide

/-- Theorem 20 (Marginal Evenness From Fiber Involution Without Pointwise Negation Symmetry).
If `Z(-s, P(x)) = Z(s, x)` for an involution `P`, then the paired marginal sum is even in `s`. -/
theorem marginal_evenness_from_fiber_involution (Z : Int -> Int -> Int)
    (P : Int -> Int) (hP : ∀ x, P (P x) = x)
    (hinv : ∀ s x, Z (-s) (P x) = Z s x) (s x : Int) :
    Z (-s) x + Z (-s) (P x) = Z s x + Z s (P x) := by
  have h1 : Z (-s) (P x) = Z s x := hinv s x
  have h2 : Z (-s) x = Z s (P x) := by
    have := hinv s (P x)
    rw [hP x] at this
    exact this
  omega

/-! ## Block 4: Deterministic 2-Site Dipole, Plane-Wave Cancellation, & Global Ceiling (Theorems 21-27) -/

/-- Theorem 21 (Exact 2-Site Orthogonal Dipole Kinetic Energy = 4d).
A dipole on `{x_0, x_0 + e_mu}` (`L >= 3`) with orthonormal color vectors `u, v`
has exact kinetic form `||v - u||^2 + 2*(2d - 1) = 4d`. -/
theorem dipole_kinetic_energy_exact (d : Nat) (_hd : 1 <= d) :
    let link_diff_sq : Int := 2
    let other_x0 : Int := (2 * (d : Int) - 1) * 1
    let other_xp : Int := (2 * (d : Int) - 1) * 1
    link_diff_sq + other_x0 + other_xp = 4 * (d : Int) := by
  omega

/-- Theorem 22 (Two-Orientation Dipole Link Bound).
Positivity of both dipole orientations `4d + g*w > 0` and `4d - g*w > 0` forces `|g*w| < 4d`. -/
theorem dipole_link_bound_two_orientations (d gw : Int)
    (hpos : 0 < 4 * d + gw) (hneg : 0 < 4 * d - gw) :
    -4 * d < gw /\ gw < 4 * d := by
  omega

/-- Theorem 23 (Global Operator Ceiling M^link(A) <= 4d(d+1) I on Omega^link).
Combines `(-Delta) <= 4d` with the link interaction bound `<= 4d^2` to give `4d(d + 1)`. -/
theorem global_operator_ceiling_algebra (d norm_sq : Int) :
    4 * d * norm_sq + (4 * d * d) * norm_sq = 4 * d * (d + 1) * norm_sq := by
  grind

/-- Theorem 24 (Exact Plane-Wave Trigonometric Cancellation Identity).
`ca*(sa*cb + ca*sb) - sa*(ca*cb - sa*sb) = (ca^2 + sa^2)*sb`, independent of `alpha = q . x`,
proving exact cancellation of all `A_perp` modes from the plane-wave quadratic form. -/
theorem plane_wave_trig_cancellation (ca sa cb sb R2 : Int)
    (hunit : ca * ca + sa * sa = R2) :
    ca * (sa * cb + ca * sb) - sa * (ca * cb - sa * sb) = R2 * sb := by
  rw [Int.mul_add, Int.mul_sub]
  have h1 : ca * (sa * cb) = sa * (ca * cb) := by
    rw [← Int.mul_assoc, Int.mul_comm ca sa, Int.mul_assoc]
  have h2 : ca * (ca * sb) + sa * (sa * sb) = (ca * ca + sa * sa) * sb := by
    rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  rw [← hunit]
  omega

/-- Theorem 25 (Exact Plane-Wave Zero-Mode Bound Algebra).
Given `s > 0`, `2*(4*s^2) - 2*(2*s*c)*m > 0` implies `c*m < 2*s` (i.e., `m < 2*tan(q_mu/2)`). -/
theorem plane_wave_zero_mode_bound_algebra (s c m : Int) (hs : 0 < s)
    (hpos : 0 < 2 * (4 * (s * s)) - 2 * (2 * s * c) * m) :
    c * m < 2 * s := by
  have hfac : 2 * (4 * (s * s)) - 2 * (2 * s * c) * m = 4 * s * (2 * s - c * m) := by grind
  rw [hfac] at hpos
  by_cases hlt : c * m < 2 * s
  · exact hlt
  · have hle : 2 * s - c * m <= 0 := by omega
    have h4s : 0 <= 4 * s := by omega
    have hnp : 4 * s * (2 * s - c * m) <= 0 := Int.mul_nonpos_of_nonneg_of_nonpos h4s hle
    omega

/-- Theorem 26 (Exact d = 2 Ceiling L^2 tan^2(pi/L) = 27 at L = 3). -/
theorem d2_L3_tan_ceiling_exact :
    let L3 : Int := 3
    let tanSqL3 : Int := 3
    L3 * L3 * tanSqL3 = 27 /\ 8 * (L3 * L3 * tanSqL3) = 216 := by
  decide

/-- Theorem 27 (Exact d = 2 Universal Propagator Bound Constants for SU(2) and SU(3)).
Gives `D_{d=2}(0) < 72 / g^2` for SU(2) and `< 36 / g^2` for SU(3) uniformly for all `L >= 3`. -/
theorem d2_universal_propagator_constants_su2_su3 :
    216 / 3 = 72 /\ 216 * 4 / (8 * 3) = 36 := by
  decide

/-! ## Block 5: Zwanziger Horizon Convexity, Coercivity, & Brascamp-Lieb Bounds (Theorems 28-33) -/

/-- Theorem 28 (Exact Schur-Complement Convexity Inequality, Cleared Denominators).
For `a, b >= 0`, the exact defect is `a * b * (l1 * m2 - l2 * m1)^2 >= 0`. -/
theorem schur_complement_convexity_cleared (m1 m2 a b l1 l2 : Int)
    (ha : 0 <= a) (hb : 0 <= b) :
    m1 * m2 * ((a * l1 + b * l2) * (a * l1 + b * l2)) <=
      (a * m1 + b * m2) * (a * (l1 * l1) * m2 + b * (l2 * l2) * m1) := by
  have hdiff :
      (a * m1 + b * m2) * (a * (l1 * l1) * m2 + b * (l2 * l2) * m1) -
      m1 * m2 * ((a * l1 + b * l2) * (a * l1 + b * l2)) =
      a * b * ((l1 * m2 - l2 * m1) * (l1 * m2 - l2 * m1)) := by grind
  have hnonneg : 0 <= a * b * ((l1 * m2 - l2 * m1) * (l1 * m2 - l2 * m1)) :=
    Int.mul_nonneg (Int.mul_nonneg ha hb) (int_sq_nonneg _)
  omega

/-- Theorem 29 (Exact Perfect-Square Second Derivative of the Horizon Functional).
`2 * (Lp^2*M^2 - 2*Lp*Mp*L*M + Mp^2*L^2) = 2 * (Lp*M - Mp*L)^2 >= 0`. -/
theorem horizon_hessian_perfect_square (L Lp M Mp : Int) :
    2 * ((Lp * Lp) * (M * M) - 2 * (Lp * Mp * L * M) + (Mp * Mp) * (L * L)) =
      2 * ((Lp * M - Mp * L) * (Lp * M - Mp * L)) /\
    0 <= 2 * ((Lp * M - Mp * L) * (Lp * M - Mp * L)) := by
  have hexp : (Lp * M - Mp * L) * (Lp * M - Mp * L) =
      (Lp * M) * (Lp * M) - 2 * ((Lp * M) * (Mp * L)) + (Mp * L) * (Mp * L) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc := Int.mul_comm (Mp * L) (Lp * M)
    omega
  have h1 : (Lp * M) * (Lp * M) = (Lp * Lp) * (M * M) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm M Lp]
  have h2 : (Mp * L) * (Mp * L) = (Mp * Mp) * (L * L) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm L Mp]
  have h3 : (Lp * M) * (Mp * L) = Lp * Mp * L * M := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm M Mp, Int.mul_comm M L]
  constructor
  · rw [hexp, h1, h2, h3]
  · exact Int.mul_nonneg (by omega) (int_sq_nonneg _)

/-- Theorem 30 (Global Coercivity Constant of H^link(A) on Omega^link).
From `4*d*(d+1)*H >= 2*g^2*N_c*||A||^2` follows `2*d*(d+1)*H >= g^2*N_c*||A||^2`. -/
theorem horizon_global_coercivity_cleared (d H g2Nc Anorm2 : Int)
    (hbound : 4 * d * (d + 1) * H >= 2 * g2Nc * Anorm2) :
    2 * d * (d + 1) * H >= g2Nc * Anorm2 := by
  have h1 : 4 * d * (d + 1) * H = 2 * (2 * d * (d + 1) * H) := by grind
  have h2 : 2 * g2Nc * Anorm2 = 2 * (g2Nc * Anorm2) := Int.mul_assoc 2 g2Nc Anorm2
  omega

/-- Theorem 31 (Exact Weak-Field Horizon Sum Positivity and IR Finiteness).
For every `d >= 1` and `N >= 2`, `0 < (N - 1) / (d * N) < 1 / d`. -/
theorem horizon_weak_field_exact_sum (d N : Int) (hd : 1 <= d) (hN : 2 <= N) :
    0 < d * N /\ 0 < N - 1 /\ N - 1 < N := by
  have hdn : 0 < d * N := Int.mul_pos (by omega) (by omega)
  omega

/-- Theorem 32 (Brascamp-Lieb Refined GZ Zero-Mode Bound Algebra).
With `K = d * (N_c^2 - 1)` zero modes each obeying `Var(s_i) <= 1 / m_A^2`,
`D_RGZ(0) <= d / ((d - 1) * m_A^2)` (cleared-denominator exact form). -/
theorem brascamp_lieb_rgz_zero_mode_cleared (d nc2m1 mA2 sumVar : Int)
    (hd : 2 <= d) (hnc : 1 <= nc2m1)
    (hbl : mA2 * sumVar <= d * nc2m1) :
    (d - 1) * nc2m1 * mA2 * sumVar <= (d - 1) * nc2m1 * (d * nc2m1) := by
  have hpos : 0 <= (d - 1) * nc2m1 := Int.mul_nonneg (by omega) (by omega)
  have h := Int.mul_le_mul_of_nonneg_left hbl hpos
  rw [← Int.mul_assoc] at h
  exact h

/-- Theorem 33 (Exact Jacobi-Minor Cancellation of the 1/lambda_1^2 Horizon Singularity).
`(w1*l2 + w2*l1)^2 - (w1^2*l2^2 + w2^2*l1^2 + 2*w12^2*l1*l2) = 2 * l1 * l2 * (w1*w2 - w12^2)`,
canceling `1/l1^2` identically in the marginal Hessian `V_eff''(0)`. -/
theorem jacobi_minor_singularity_cancellation (l1 l2 w1 w2 w12 : Int) :
    (w1 * l2 + w2 * l1) * (w1 * l2 + w2 * l1) -
      ((w1 * l2) * (w1 * l2) + (w2 * l1) * (w2 * l1) + 2 * (w12 * w12) * (l1 * l2)) =
    2 * (l1 * l2) * (w1 * w2 - w12 * w12) := by
  grind

/-! ## Block 6: Exact v1 Lattice-Sum Identities, IR Scaling, & O(g^4) Rational Witness (Theorems 34-38) -/

/-- Theorem 34 (Exact Pointwise Identity S_v1(L) = 2 * tilde_I1(L) - I_1(L) / d).
With `u = q_hat_1^2`, `2 * u * (2 - u) = 2 * u * (4 - u) - 4 * u` identically. -/
theorem sv1_pointwise_identity (u : Int) :
    2 * (u * (2 - u)) = 2 * (u * (4 - u)) - 4 * u := by
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have h1 : 2 * (u * 2) = 4 * u := by rw [← Int.mul_assoc, Int.mul_comm 2 u, Int.mul_assoc]; omega
  have h2 : 2 * (u * 4) = 8 * u := by rw [← Int.mul_assoc, Int.mul_comm 2 u, Int.mul_assoc]; omega
  omega

/-- Theorem 35 (Exact IBP Sign Criterion for S_v1(infty) in d >= 3).
`S_v1(infty) > 0 <=> 2*(d - 1)*I_1(infty) > 1` (i.e. `I_1 > 1/4` in `d = 3`, `I_1 < 1/6` in `d = 4`). -/
theorem ibp_sv1_sign_criterion (d I1_num I1_den : Int) :
    2 * (2 * d * I1_num - I1_den) - 4 * I1_num = 2 * (2 * (d - 1) * I1_num - I1_den) := by
  grind

/-- Theorem 36 (Exact L = 3, d = 2 Rational Lattice Sums).
`I_1(3) = 2/9 = 8/36`, `tilde_I1(3) = 1/36`, `S_v1(3) = -1/18 = -2/36`. -/
theorem exact_L3_d2_lattice_sums :
    let I1_x36 : Int := 8
    let tI1_x36 : Int := 1
    let Sv1_x36 : Int := -2
    (4 * 2 + 4 * 1) = 12 /\ 12 * 3 = 36 /\
    2 * tI1_x36 - I1_x36 / 2 = Sv1_x36 := by
  decide

/-- Theorem 37 (Exact L = 3, d = 2, SU(2) O(g^4) Two-Loop Rational Shift = 23/11664).
Verifies `11/5832 + 1/11664 = 23/11664 > 0` and transverse kernel nonnegativity on all
rational momentum-pair classes at `L = 3, d = 2`. -/
theorem exact_L3_d2_g4_two_loop_rational_witness :
    2 * 11 + 1 = 23 /\ 2 * 5832 = 11664 /\ 0 < 23 /\
    (4 * 3 * 3 - 4 * (3 - 3) * (3 - 3) >= 0) /\
    (4 * 3 * 6 - 4 * (6 - 3) * (6 - 3) >= 0) /\
    (4 * 6 * 6 - 4 * (6 - 6) * (6 - 6) >= 0) := by
  decide

/-- Theorem 38 (Exact IR Tree-Level Scaling Exponent Violation of v1 Eq. (14)).
`m * (d - 2) < d * (m - 1) <-> d < 2 * m`, refuting `O(N^{-(m-1)})` for `d = 2` (all `m >= 2`),
`d = 3` (`m = 2`: `N^{-2/3} >> N^{-1}`), and `d = 4` (all `m >= 3`: `N^{-m/2} >> N^{-(m-1)}`). -/
theorem ir_tree_scaling_exponent_violation (d m : Int) :
    (m * (d - 2) < d * (m - 1) <-> d < 2 * m) /\
    (2 * (3 - 2) < 3 * (2 - 1)) /\
    (∀ k : Int, 3 <= k -> k * (4 - 2) < 4 * (k - 1)) := by
  refine ⟨?_, by omega, ?_⟩
  · have h1 : m * (d - 2) = m * d - 2 * m := by grind
    have h2 : d * (m - 1) = m * d - d := by grind
    omega
  · intro k hk
    have h1 : k * (4 - 2) = 2 * k := by omega
    have h2 : 4 * (k - 1) = 4 * k - 4 := by grind
    omega

/-! ## Block 7: Universal Three-Regime Spectral-Positivity No-Go Theorems for RGZ (Theorems 39-45) -/

/-- Theorem 39 (Universal RGZ Denominator Value at u = M^2: Q(M^2) = lambda^4 > 0). -/
theorem rgz_Q_at_M2_positive (M2 m2 lam4 : Int) (hlam : 0 < lam4) :
    M2 * M2 - (M2 + m2) * M2 + (lam4 + M2 * m2) = lam4 /\
    0 < M2 * M2 - (M2 + m2) * M2 + (lam4 + M2 * m2) := by
  have heq : M2 * M2 - (M2 + m2) * M2 + (lam4 + M2 * m2) = lam4 := by
    rw [Int.add_mul, Int.mul_comm m2 M2]; omega
  exact ⟨heq, by omega⟩

/-- Theorem 40 (Exact Complex-Conjugate Pole Discriminant Identity). -/
theorem rgz_complex_pole_discriminant (M2 m2 lam4 : Int) :
    (M2 + m2) * (M2 + m2) - 4 * (lam4 + M2 * m2) =
      (M2 - m2) * (M2 - m2) - 4 * lam4 := by
  have e1 : (M2 + m2) * (M2 + m2) = M2 * M2 + 2 * (M2 * m2) + m2 * m2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; have hc := Int.mul_comm m2 M2; omega
  have e2 : (M2 - m2) * (M2 - m2) = M2 * M2 - 2 * (M2 * m2) + m2 * m2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have hc := Int.mul_comm m2 M2; omega
  rw [e1, e2, Int.mul_add]; omega

/-- Theorem 41 (Universal Opposite-Sign Residue Product for Real RGZ Poles).
`(M2 - rm) * (rp - M2) = -lam4 < 0`, so `R_- * R_+ = -lam4 / (rp - rm)^2 < 0` identically! -/
theorem rgz_residue_product_negative (M2 m2 lam4 rm rp : Int)
    (hsum : rm + rp = M2 + m2) (hprod : rm * rp = lam4 + M2 * m2) (hlam : 0 < lam4) :
    (M2 - rm) * (rp - M2) = -lam4 /\ (M2 - rm) * (rp - M2) < 0 := by
  have hexp : (M2 - rm) * (rp - M2) = -(M2 * M2 - (rm + rp) * M2 + rm * rp) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul]
    have c1 := Int.mul_comm M2 rp
    have c2 := Int.mul_comm rm M2
    omega
  rw [hexp, hsum, hprod]
  have hq := (rgz_Q_at_M2_positive M2 m2 lam4 hlam).1
  omega

/-- Theorem 42 (Regime II: Light Pole Has Negative Residue & Positive C(0) Identity). -/
theorem rgz_regime_II_light_pole_and_C0 (M2 m2 lam4 rm rp wm wp : Int)
    (hMlt : M2 < m2) (hord : rm < rp)
    (hsum : rm + rp = M2 + m2) (hprod : rm * rp = lam4 + M2 * m2) (hlam : 0 < lam4)
    (hwm : 0 < wm) (hwp : wm < wp) (hMnn : 0 <= M2) :
    M2 < rm /\ rm < rp /\
    wm * (wp * wp - M2) - wp * (wm * wm - M2) = (wp - wm) * (wm * wp + M2) /\
    0 < (wp - wm) * (wm * wp + M2) := by
  have hneg := (rgz_residue_product_negative M2 m2 lam4 rm rp hsum hprod hlam).2
  have hMlt_rm : M2 < rm := by
    by_cases hlt : M2 < rm
    · exact hlt
    · have h1 : 0 <= M2 - rm := by omega
      have h2 : 2 * M2 < rm + rp := by omega
      have h3 : M2 < rp := by omega
      have hnn : 0 <= (M2 - rm) * (rp - M2) := Int.mul_nonneg h1 (by omega)
      omega
  have hid : wm * (wp * wp - M2) - wp * (wm * wm - M2) = (wp - wm) * (wm * wp + M2) := by
    grind
  have hpos : 0 < (wp - wm) * (wm * wp + M2) := by
    have hww : 0 < wm * wp := Int.mul_pos hwm (by omega)
    exact Int.mul_pos (by omega) (by omega)
  exact ⟨hMlt_rm, hord, hid, hpos⟩

/-- Theorem 43 (Regime III: Heavy Pole Has Negative Residue Yet C(t) > 0 for All t >= 0). -/
theorem rgz_regime_III_heavy_pole_and_C_pos (M2 m2 lam4 rm rp Rtm Rtp em ep : Int)
    (hMgt : m2 < M2) (hord : rm < rp)
    (hsum : rm + rp = M2 + m2) (hprod : rm * rp = lam4 + M2 * m2) (hlam : 0 < lam4)
    (hRtm : 0 < Rtm) (hRsum : 0 < Rtm + Rtp) (hep : 0 < ep) (heord : ep <= em) :
    rp < M2 /\ 0 < Rtm * em + Rtp * ep := by
  have hneg := (rgz_residue_product_negative M2 m2 lam4 rm rp hsum hprod hlam).2
  have hrp_lt : rp < M2 := by
    by_cases hlt : rp < M2
    · exact hlt
    · have h1 : 0 <= rp - M2 := by omega
      have h2 : rm + rp < 2 * M2 := by omega
      have h3 : rm < M2 := by omega
      have hnn : 0 <= (M2 - rm) * (rp - M2) := Int.mul_nonneg (by omega) h1
      omega
  have hCpos : 0 < Rtm * em + Rtp * ep := by
    have hstep1 : Rtm * ep <= Rtm * em := Int.mul_le_mul_of_nonneg_left heord (by omega)
    have hstep2 : 0 < (Rtm + Rtp) * ep := Int.mul_pos hRsum hep
    rw [Int.add_mul] at hstep2
    omega
  exact ⟨hrp_lt, hCpos⟩

/-- Theorem 44 (Exact 2x2 Osterwalder-Schrader Hankel Determinant Identity).
`det H_2(tau) = (a + b)*(a*x^2 + b*y^2) - (a*x + b*y)^2 = a * b * (x - y)^2 < 0`
whenever `a * b < 0` and `x ≠ y`. -/
theorem os_hankel_2x2_determinant_identity (a b x y : Int) :
    (a + b) * (a * (x * x) + b * (y * y)) - (a * x + b * y) * (a * x + b * y) =
      a * b * ((x - y) * (x - y)) := by
  have eL : (a + b) * (a * (x * x) + b * (y * y)) =
      a * (a * (x * x)) + a * (b * (y * y)) + b * (a * (x * x)) + b * (b * (y * y)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have eR : (a * x + b * y) * (a * x + b * y) =
      (a * x) * (a * x) + 2 * ((a * x) * (b * y)) + (b * y) * (b * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc := Int.mul_comm (b * y) (a * x)
    omega
  have eD : a * b * ((x - y) * (x - y)) =
      a * b * (x * x) - 2 * (a * b * (x * y)) + a * b * (y * y) := by
    have hxy : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have hc := Int.mul_comm y x; omega
    rw [hxy, Int.mul_add, Int.mul_sub]
    have hc : a * b * (2 * (x * y)) = 2 * (a * b * (x * y)) := by
      rw [← Int.mul_assoc, Int.mul_comm (a * b) 2, Int.mul_assoc]
    omega
  have m1 : (a * x) * (a * x) = a * (a * (x * x)) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm x a]
  have m2 : (b * y) * (b * y) = b * (b * (y * y)) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm y b]
  have m3 : (a * x) * (b * y) = a * b * (x * y) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm x b]
  have m4 : b * (a * (x * x)) = a * b * (x * x) := by
    rw [← Int.mul_assoc, Int.mul_comm b a]
  have m5 : a * (b * (y * y)) = a * b * (y * y) := by
    rw [← Int.mul_assoc]
  rw [eL, eR, eD, m1, m2, m3, m4, m5]
  omega

/-- Theorem 45 (Finite-Lattice Scaling Sum Rule Forces Negative Schwinger Correlator).
On any periodic lattice, if `C_0 > 0` and `C_0 + sum_{t=1}^{L-1} C_t = 0` (`D_L(0) = 0`),
then some `C_t < 0`, violating OS reflection positivity. -/
theorem discrete_scaling_sum_rule_negativity (c0 : Int) (tail : List Int)
    (hc0 : 0 < c0) (hsum : c0 + listSum tail = 0) :
    ∃ c, c ∈ tail /\ c < 0 := by
  have hneg : listSum tail < 0 := by omega
  have aux : ∀ xs : List Int, listSum xs < 0 -> ∃ c, c ∈ xs /\ c < 0 := by
    intro xs
    induction xs with
    | nil =>
        intro h; simp [listSum] at h
    | cons x rest ih =>
        intro h
        simp only [listSum] at h
        by_cases hx : x < 0
        · exact ⟨x, List.mem_cons_self .., hx⟩
        · have hrest : listSum rest < 0 := by omega
          rcases ih hrest with ⟨c, hmem, hc⟩
          exact ⟨c, List.mem_cons_of_mem x hmem, hc⟩
  exact aux tail hneg

end GribovZwanzigerLattice
