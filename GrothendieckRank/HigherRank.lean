import Mathlib

/-!
# Additive envelope of basis vectors in rank at least three

Let `A` be a commutative ring, `n ≥ 3`, and `h` a function from vectors of `A^n` to an
abelian group that is additive on every pair of columns of every elementary frame.
Then `h` agrees with one additive map on every column of every elementary frame.
No hypothesis on the units of `A` is used.
-/

open Matrix

namespace GrothendieckRank

variable {A : Type*} [CommRing A] {H : Type*} [AddCommGroup H] {n : ℕ}

/-- The `k`-th column of a square matrix. -/
def col (g : Matrix (Fin n) (Fin n) A) (k : Fin n) : Fin n → A := fun r => g r k

/-- Frames reachable from the standard basis by elementary column operations. -/
inductive Reach : Matrix (Fin n) (Fin n) A → Prop
  | one : Reach 1
  | step {g : Matrix (Fin n) (Fin n) A} (a b : Fin n) (hab : a ≠ b) (c : A) :
      Reach g → Reach (g * transvection a b c)

/-- Additivity on pairs of columns of elementary frames. -/
def PartAdd (h : (Fin n → A) → H) : Prop :=
  ∀ g : Matrix (Fin n) (Fin n) A, Reach g → ∀ i j : Fin n, i ≠ j →
    h (col g i + col g j) = h (col g i) + h (col g j)

lemma col_step_same (g : Matrix (Fin n) (Fin n) A) (a b : Fin n) (c : A) :
    col (g * transvection a b c) b = col g b + c • col g a := by
  funext r; simp [col, mul_transvection_apply_same]

lemma col_step_ne (g : Matrix (Fin n) (Fin n) A) (a b k : Fin n) (hk : k ≠ b) (c : A) :
    col (g * transvection a b c) k = col g k := by
  funext r
  simp only [col]
  exact mul_transvection_apply_of_ne _ _ _ _ hk c g

lemma exists_third (hn : 3 ≤ n) (a b : Fin n) : ∃ m : Fin n, m ≠ a ∧ m ≠ b := by
  classical
  by_contra hcon
  push_neg at hcon
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := by
    intro m _
    by_cases hma : m = a
    · simp [hma]
    · simp [hcon m hma]
  have h1 := Finset.card_le_card hsub
  have h2 : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  simp at h1
  omega

/-- The increment of `h` along column `i`, starting from column `j`. -/
def beta (h : (Fin n → A) → H) (g : Matrix (Fin n) (Fin n) A) (i j : Fin n) (t : A) : H :=
  h (col g j + t • col g i) - h (col g j)

variable {h : (Fin n → A) → H}

/-- The Steinberg relation: increments add, and the starting column does not matter. -/
lemma beta_add (hh : PartAdd h) {g : Matrix (Fin n) (Fin n) A} (hg : Reach g)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t s : A) :
    beta h g i j (t + s) = beta h g i j t + beta h g i k s := by
  have hg1 : Reach (g * transvection i j t) := Reach.step i j hij t hg
  have hg2 : Reach (g * transvection i j t * transvection i k s) := Reach.step i k hik s hg1
  have hg3 : Reach (g * transvection i j (t + s)) := Reach.step i j hij (t + s) hg
  have E2 := hh _ hg2 j k hjk
  have E3 := hh _ hg3 j k hjk
  have c1 : col (g * transvection i j t * transvection i k s) j = col g j + t • col g i := by
    rw [col_step_ne _ _ _ _ hjk, col_step_same]
  have c2 : col (g * transvection i j t * transvection i k s) k = col g k + s • col g i := by
    rw [col_step_same, col_step_ne _ _ _ _ hjk.symm, col_step_ne _ _ _ _ hij]
  have c3 : col (g * transvection i j (t + s)) j = col g j + (t + s) • col g i := col_step_same _ _ _ _
  have c4 : col (g * transvection i j (t + s)) k = col g k := col_step_ne _ _ _ _ hjk.symm _
  rw [c1, c2] at E2
  rw [c3, c4] at E3
  have hv : col g j + t • col g i + (col g k + s • col g i)
      = col g j + (t + s) • col g i + col g k := by
    rw [add_smul]; abel
  rw [hv] at E2
  unfold beta
  have : h (col g j + (t + s) • col g i)
      = h (col g j + t • col g i) + h (col g k + s • col g i) - h (col g k) := by
    rw [eq_sub_iff_add_eq, ← E3, E2]
  rw [this]; abel

lemma beta_zero (g : Matrix (Fin n) (Fin n) A) (i j : Fin n) : beta h g i j 0 = 0 := by
  simp [beta]

lemma beta_indep (hh : PartAdd h) {g : Matrix (Fin n) (Fin n) A} (hg : Reach g)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (s : A) :
    beta h g i j s = beta h g i k s := by
  by_cases hjk : j = k
  · rw [hjk]
  · have := beta_add hh hg hij hik hjk 0 s
    rwa [zero_add, beta_zero, zero_add] at this

lemma beta_additive (hh : PartAdd h) (hn : 3 ≤ n) {g : Matrix (Fin n) (Fin n) A} (hg : Reach g)
    {i j : Fin n} (hij : i ≠ j) (t s : A) :
    beta h g i j (t + s) = beta h g i j t + beta h g i j s := by
  obtain ⟨k, hki, hkj⟩ := exists_third hn i j
  rw [beta_add hh hg hij (Ne.symm hki) (Ne.symm hkj), beta_indep hh hg (Ne.symm hki) hij]

/-- A fixed partner index different from `i`. -/
noncomputable def partner (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩

lemma partner_ne (hn : 3 ≤ n) (i : Fin n) : i ≠ partner hn i := by
  unfold partner
  split_ifs with h0
  · rw [h0]; intro h; simp [Fin.ext_iff] at h
  · exact h0

/-- The coordinate increments in the standard frame. -/
noncomputable def alpha (h : (Fin n → A) → H) (hn : 3 ≤ n) (i : Fin n) (t : A) : H :=
  beta h 1 i (partner hn i) t

/-- The candidate additive extension. -/
noncomputable def T (h : (Fin n → A) → H) (hn : 3 ≤ n) (x : Fin n → A) : H :=
  ∑ i, alpha h hn i (x i)

lemma T_add (hh : PartAdd h) (hn : 3 ≤ n) (x y : Fin n → A) :
    T h hn (x + y) = T h hn x + T h hn y := by
  unfold T alpha
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact beta_additive hh hn Reach.one (partner_ne hn i) _ _

/-- The extension as an additive homomorphism. -/
noncomputable def Tadd (hh : PartAdd h) (hn : 3 ≤ n) : (Fin n → A) →+ H where
  toFun := T h hn
  map_zero' := by simp [T, alpha, beta_zero]
  map_add' := T_add hh hn

lemma col_one (i : Fin n) : col (1 : Matrix (Fin n) (Fin n) A) i = Pi.single i 1 := by
  funext r; simp [col, Matrix.one_apply, Pi.single_apply]

lemma T_single (hn : 3 ≤ n) (i : Fin n) (t : A) :
    T h hn (t • col (1 : Matrix (Fin n) (Fin n) A) i) = alpha h hn i t := by
  unfold T
  rw [Finset.sum_eq_single i]
  · simp [col_one]
  · intro k _ hk
    simp [col_one, hk, alpha, beta_zero]
  · simp

/-- The invariant carried along elementary moves. -/
def Q (h : (Fin n → A) → H) (hn : 3 ≤ n) (g : Matrix (Fin n) (Fin n) A) : Prop :=
  (∀ i j : Fin n, i ≠ j → ∀ t : A, beta h g i j t = T h hn (t • col g i)) ∧
  ∀ k : Fin n, h (col g k) = T h hn (col g k)

lemma Q_one (hh : PartAdd h) (hn : 3 ≤ n) : Q h hn 1 := by
  constructor
  · intro i j hij t
    rw [T_single, alpha, beta_indep hh Reach.one hij (partner_ne hn i)]
  · intro k
    have hT := T_single (h := h) hn k 1
    rw [one_smul] at hT
    rw [hT, alpha, beta, one_smul]
    have e := hh 1 Reach.one (partner hn k) k (partner_ne hn k).symm
    rw [e]; abel

lemma Q_step (hh : PartAdd h) (hn : 3 ≤ n) {g : Matrix (Fin n) (Fin n) A} (hg : Reach g)
    (a b : Fin n) (hab : a ≠ b) (c : A) (hQ : Q h hn g) :
    Q h hn (g * transvection a b c) := by
  obtain ⟨hQ1, hQ2⟩ := hQ
  have hg' : Reach (g * transvection a b c) := Reach.step a b hab c hg
  have Tad := T_add hh hn
  constructor
  · intro i j hij t
    by_cases hib : i = b
    · subst hib
      obtain ⟨m, hma, hmb⟩ := exists_third hn a i
      rw [beta_indep hh hg' hij (Ne.symm hmb)]
      have hg'' : Reach (g * transvection i m t) := Reach.step i m (Ne.symm hmb) t hg
      have k1 := hQ1 i m (Ne.symm hmb) t
      have k2 := beta_indep hh hg'' (i := a) (j := m) (k := i) (Ne.symm hma) hab (t * c)
      have k3 := hQ1 a i hab (t * c)
      have d1 : col (g * transvection i m t) m = col g m + t • col g i := col_step_same _ _ _ _
      have d2 : col (g * transvection i m t) a = col g a := col_step_ne _ _ _ _ (Ne.symm hma) _
      have d3 : col (g * transvection i m t) i = col g i := col_step_ne _ _ _ _ (Ne.symm hmb) _
      unfold beta at k1 k2 k3 ⊢
      rw [d1, d2, d3] at k2
      rw [col_step_ne _ _ _ _ hmb, col_step_same]
      have hv : col g m + t • (col g i + c • col g a)
          = col g m + t • col g i + (t * c) • col g a := by
        rw [smul_add, MulAction.mul_smul]; abel
      rw [hv, smul_add, ← MulAction.mul_smul, Tad, ← k3, ← k1, ← k2]
      abel
    · obtain ⟨m, hmi, hmb⟩ := exists_third hn i b
      rw [beta_indep hh hg' hij (Ne.symm hmi)]
      unfold beta
      rw [col_step_ne _ _ _ _ hmb, col_step_ne _ _ _ _ hib]
      exact hQ1 i m (Ne.symm hmi) t
  · intro k
    by_cases hkb : k = b
    · subst hkb
      rw [col_step_same, Tad, ← hQ2 k, ← hQ1 a k hab c]
      unfold beta; abel
    · rw [col_step_ne _ _ _ _ hkb]; exact hQ2 k

/-- **Main theorem.** In rank `n ≥ 3`, over any commutative ring, a function that is additive
on pairs of columns of elementary frames agrees on every such column with one additive map. -/
theorem additive_extension (hh : PartAdd h) (hn : 3 ≤ n) :
    ∃ L : (Fin n → A) →+ H, ∀ g : Matrix (Fin n) (Fin n) A, Reach g →
      ∀ k : Fin n, h (col g k) = L (col g k) := by
  refine ⟨Tadd hh hn, fun g hg => ?_⟩
  have : Q h hn g := by
    induction hg with
    | one => exact Q_one hh hn
    | step a b hab c hg ih => exact Q_step hh hn hg a b hab c ih
  exact this.2

end GrothendieckRank
