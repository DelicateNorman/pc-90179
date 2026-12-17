import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-!
An arbitrary finite-product decomposability certificate, PC-90179.
The input is the four single-site PSD tests in the accompanying proof.
The output is an explicit PSD + partial transpose of PSD decomposition.
-/
open Matrix
open scoped ComplexOrder
noncomputable section

namespace Threshold

variable {I N : Type}

def hp (s : Finset I) (A : I → Matrix N N ℂ) : Matrix N N ℂ :=
  Matrix.of fun x y => ∏ i ∈ s, A i x y

lemma hp_zero (A : I → Matrix N N ℂ) :
    hp ∅ A = vecMulVec (fun _ => (1 : ℂ)) (star (fun _ => (1 : ℂ))) := by
  ext
  simp [hp, vecMulVec]

lemma hp_insert [DecidableEq I] (A : I → Matrix N N ℂ)
    {s : Finset I} {i : I} (hi : i ∉ s) :
    hp (insert i s) A = (A i) ⊙ (hp s A) := by
  ext
  simp [hp, Finset.prod_insert hi]

variable [Fintype N]

lemma hp_pos {A : I → Matrix N N ℂ}
    (h : ∀ i, (A i).PosSemidef) (s : Finset I) : (hp s A).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [hp_zero]; exact posSemidef_vecMulVec_self_star _
  | @insert i s hi ih =>
    rw [hp_insert A hi]
    exact (h i).hadamard ih

lemma hp_mono {A B : I → Matrix N N ℂ} (ha : ∀ i, (A i).PosSemidef)
    (hab : ∀ i, (B i - A i).PosSemidef) (s : Finset I) :
    (hp s B - hp s A).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [hp_zero, hp_zero, sub_self]; exact PosSemidef.zero
  | @insert i s hi ih =>
    have hb : (B i).PosSemidef := by simpa using (hab i).add (ha i)
    rw [hp_insert B hi, hp_insert A hi]
    convert! (hb.hadamard ih).add ((hab i).hadamard (hp_pos ha s)) using 1
    ext
    simp only [Matrix.sub_apply, Matrix.add_apply, hadamard_apply]
    ring

-- Nonnegative parity sums even when C is not PSD.
lemma parity {B C : I → Matrix N N ℂ}
    (hp' : ∀ i, (B i + C i).PosSemidef)
    (hm : ∀ i, (B i - C i).PosSemidef)
    (s : Finset I) :
    (hp s B + hp s C).PosSemidef ∧ (hp s B - hp s C).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [hp_zero, hp_zero, sub_self]
    have h := posSemidef_vecMulVec_self_star (fun _ : N => (1 : ℂ))
    exact ⟨h.add h, PosSemidef.zero⟩
  | @insert i s hi ih =>
    rw [hp_insert B hi, hp_insert C hi]
    constructor
    · convert! (((hp' i).hadamard ih.1).add
        ((hm i).hadamard ih.2)).smul (show (0:ℝ) ≤ 1/2 by norm_num) using 1
      ext
      simp only [Matrix.smul_apply, Complex.real_smul, Matrix.sub_apply, Matrix.add_apply, hadamard_apply]
      push_cast
      ring
    · convert! (((hp' i).hadamard ih.2).add
        ((hm i).hadamard ih.1)).smul (show (0:ℝ) ≤ 1/2 by norm_num) using 1
      ext
      simp only [Matrix.smul_apply, Complex.real_smul, Matrix.sub_apply, Matrix.add_apply, hadamard_apply]
      push_cast
      ring


lemma even_gap {P B C : I → Matrix N N ℂ}
    (hp' : ∀ i, (P i).PosSemidef)
    (he : ∀ i, (B i + C i - (2:ℝ) • P i).PosSemidef)
    (ho : ∀ i, (B i - C i).PosSemidef)
    (s : Finset I) :
    (hp s B + hp s C - (2:ℝ) • hp s P).PosSemidef := by
  classical
  have hs : ∀ i, (B i + C i).PosSemidef := by
    intro i
    simpa using (he i).add ((hp' i).smul (show (0:ℝ) ≤ 2 by norm_num))
  induction s using Finset.induction_on with
  | empty =>
    rw [hp_zero, hp_zero, hp_zero, two_smul, sub_self]
    exact PosSemidef.zero
  | @insert i s hi ih =>
    rw [hp_insert B hi, hp_insert C hi, hp_insert P hi]
    have h := parity hs ho s
    convert! (((((he i).hadamard h.1).add ((ho i).hadamard h.2)).smul
      (show (0:ℝ) ≤ 1/2 by norm_num)).add ((hp' i).hadamard ih)) using 1
    ext
    simp only [Matrix.smul_apply, Complex.real_smul, Matrix.sub_apply, Matrix.add_apply,
      hadamard_apply]
    push_cast
    ring


lemma budget {A P : I → Matrix N N ℂ} {w : I → ℝ}
    (ha : ∀ i, (A i).PosSemidef)
    (hp' : ∀ i, (P i).PosSemidef)
    (h : ∀ i, (w i • P i - A i).PosSemidef)
    (s : Finset I) (hw : ∏ i ∈ s, w i ≤ 2) :
    ((2:ℝ) • hp s P - hp s A).PosSemidef := by
  have eq : hp s (fun i => w i • P i) = (∏ i ∈ s, w i) • hp s P := by
    ext
    simp [hp, Complex.real_smul, Finset.prod_mul_distrib]
  have h1 := hp_mono (B := fun i => w i • P i) ha h s
  rw [eq] at h1
  have h2 := (hp_pos hp' s).smul (sub_nonneg.mpr hw)
  rw [sub_smul] at h2
  simpa only [sub_add_sub_cancel] using h2.add h1

variable {A B : Type} [Fintype A] [Fintype B]

def pt (J : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun x y => J (x.1,y.2) (y.1,x.2)

def Decomp (J : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ X Y, Matrix.PosSemidef X ∧ Matrix.PosSemidef Y ∧ J = X + pt Y


/-- Assemble the two positive matrices for arbitrary numbers of factors. -/
theorem assemble {P U J : I → Matrix (A × B) (A × B) ℂ} {w : I → ℝ}
    (hp' : ∀ i, (P i).PosSemidef)
    (hu : ∀ i, (U i).PosSemidef)
    (hbound : ∀ i, (w i • P i - U i).PosSemidef)
    (hpt : ∀ i, (pt (P i)).PosSemidef)
    (he : ∀ i, (pt (U i) + pt (J i) - (2:ℝ) • pt (P i)).PosSemidef)
    (ho : ∀ i, (pt (U i) - pt (J i)).PosSemidef)
    (s : Finset I) (hw : ∏ i ∈ s, w i ≤ 2) : Decomp (hp s J) := by
  refine ⟨_, _, budget hu hp' hbound s hw,
    even_gap (P := fun i => pt (P i)) (B := fun i => pt (U i))
      (C := fun i => pt (J i)) hpt he ho s, ?_⟩
  ext ⟨x,y⟩ ⟨z,t⟩
  simp [hp, pt, Complex.real_smul]

abbrev PairMat (A B : Type) := Matrix (A × B) (A × B) ℂ

theorem local_budget {P Q K : I → PairMat A B} {a : I → ℝ}
    (hPQ : ∀ i, (P i - Q i).PosSemidef)
    (hQ : ∀ i, (Q i).PosSemidef)
    (hP : ∀ i, (pt (P i)).PosSemidef)
    (he : ∀ i, (pt (Q i) + pt (K i)).PosSemidef)
    (ho : ∀ i, (pt (Q i) - pt (K i)).PosSemidef)
    (ha : ∀ i, 0 ≤ a i)
    (s : Finset I) (hw : ∏ i ∈ s, (1 + a i) ≤ 2) :
    Decomp (hp s (fun i => P i + a i • K i)) := by
  have hp' : ∀ i, (P i).PosSemidef := fun i => by simpa using (hPQ i).add (hQ i)
  refine assemble (P := P) (U := fun i => P i + a i • Q i)
    (w := fun i => 1 + a i) hp' (fun i => (hp' i).add ((hQ i).smul (ha i)))
    ?_ hP ?_ ?_ s hw
  · intro i
    convert! (hPQ i).smul (ha i) using 1
    ext
    simp [Complex.real_smul]
    ring
  · intro i
    convert! (he i).smul (ha i) using 1
    ext
    simp [pt, Complex.real_smul]
    ring
  · intro i
    convert! (ho i).smul (ha i) using 1
    ext
    simp [pt, Complex.real_smul]
    ring


variable [Fintype I]

def liftSite (X : PairMat A B) (i : I) : PairMat (I → A) (I → B) :=
  let f := fun z : (I → A) × (I → B) => (z.1 i,z.2 i)
  X.submatrix f f

/-- Product Choi matrix in input-word versus output-word order. -/
def grouped (J : I → PairMat A B) : PairMat (I → A) (I → B) :=
  Matrix.of fun x y => ∏ i, J i (x.1 i,x.2 i) (y.1 i,y.2 i)


theorem grouped_certificate [DecidableEq I] {P Q K : I → PairMat A B} {a : I → ℝ}
    (hPQ : ∀ i, (P i - Q i).PosSemidef)
    (hQ : ∀ i, (Q i).PosSemidef)
    (hP : ∀ i, (pt (P i)).PosSemidef)
    (he : ∀ i, (pt (Q i) + pt (K i)).PosSemidef)
    (ho : ∀ i, (pt (Q i) - pt (K i)).PosSemidef)
    (ha : ∀ i, 0 ≤ a i)
    (hw : ∏ i, (1 + a i) ≤ 2) :
    Decomp (grouped (fun i => P i + a i • K i)) := by
  let f (i : I) (z : (I → A) × (I → B)) := (z.1 i,z.2 i)
  exact local_budget (P := fun i => liftSite (P i) i)
    (Q := fun i => liftSite (Q i) i) (K := fun i => liftSite (K i) i)
    (fun i => (hPQ i).submatrix (f i))
    (fun i => (hQ i).submatrix (f i))
    (fun i => (hP i).submatrix (f i))
    (fun i => (he i).submatrix (f i))
    (fun i => (ho i).submatrix (f i))
    ha Finset.univ hw


section AllOnes

variable [DecidableEq A]

def diffProj (A : Type) [DecidableEq A] : PairMat A A :=
  diagonal fun i => if i.1 = i.2 then 0 else 1

def swapOff (A : Type) [DecidableEq A] : PairMat A A :=
  (diffProj A).submatrix Prod.swap id

omit [Fintype A] in
lemma diff_pos : (diffProj A).PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  change (0:ℂ) ≤ if i.1 = i.2 then 0 else 1
  split <;> simp

lemma swap_gram (e : ℂ) (he : star e = e) (he2 : e * e = 1) :
    (diffProj A + e • swapOff A).PosSemidef := by
  let W : PairMat A A := Matrix.of fun i j =>
    (if i = j then 1 else 0) + (if i = j.swap then e else 0)
  have hw := (diff_pos (A := A)).conjTranspose_mul_mul_same W
  have entry (x y : A × A) :
      (Wᴴ * diffProj A * W) x y =
      (diffProj A x y + e * diffProj A x.swap y) +
      (diffProj A x y.swap + e * diffProj A x.swap y.swap) * e := by
    have col (a b : A × A) :
        (Wᴴ * diffProj A) a b =
        diffProj A a b + e * diffProj A a.swap b := by
      simp [Matrix.mul_apply, W, Matrix.conjTranspose_apply, add_mul, Finset.sum_add_distrib,
        ite_mul]
      rw [Finset.sum_eq_single a.swap]
      · simp [show (starRingEnd ℂ) e = e from he]
      · intro c _ h
        simp [h]
      · simp
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at col
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, col]
    simp [W, mul_add, Finset.sum_add_distrib, mul_ite]
  convert! hw.smul (show (0:ℝ) ≤ 1/2 by norm_num) using 1
  ext x y
  have flip (a b : A × A) : diffProj A a.swap b.swap = diffProj A a b := by
    simp [diffProj, diagonal_apply, Prod.swap_eq_iff_eq_swap, eq_comm]
  have flip' : diffProj A x y.swap = diffProj A x.swap y := by
    simpa using (flip x.swap y)
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, entry, flip, flip',
    swapOff, submatrix_apply, id_eq, smul_eq_mul]
  push_cast
  linear_combination -(diffProj A x y / 2) * he2


def gain (A : Type) [DecidableEq A] (u : ℝ) : PairMat A A :=
  1 + u • pt (swapOff A)

lemma base_pos : (gain A 1 - diffProj A).PosSemidef := by
  let v : A × A → ℂ := fun i => if i.1 = i.2 then 1 else 0
  convert! posSemidef_vecMulVec_self_star v using 1
  ext ⟨i,j⟩ ⟨l,m⟩
  simp [gain, swapOff, diffProj, pt, diagonal_apply, Matrix.one_apply, vecMulVec, v]
  split_ifs <;> norm_num <;> grind

lemma ppt_base : (pt (gain A 1)).PosSemidef := by
  have e : ((1 : PairMat A A) - diffProj A).PosSemidef := by
    convert! PosSemidef.diagonal (d := fun i : A × A =>
      if i.1 = i.2 then (1:ℂ) else 0) (by intro x; simp; split <;> simp) using 1
    ext x y
    simp [Matrix.one_apply, diffProj, diagonal_apply]
    split_ifs <;> simp_all
  have h := swap_gram (A := A) 1 (by simp) (by simp)
  rw [one_smul] at h
  convert! e.add h using 1
  ext ⟨i,j⟩ ⟨l,m⟩
  simp [gain, pt, Matrix.one_apply, eq_comm]
  grind


/-- No local matrix premises for the homogeneous alphabet with variable gains. -/
theorem gain_decomp (A : Type) [Fintype A] [DecidableEq A]
    {u : I → ℝ} (hu : ∀ i, 1 ≤ u i) (h : ∏ i, u i ≤ 2) :
    Decomp (grouped (fun i => gain A (u i))) := by
  classical
  have h1 : pt (diffProj A) = diffProj A := by
    ext ⟨i,j⟩ ⟨l,m⟩
    simp [pt, diffProj, diagonal_apply]
    split_ifs <;> grind
  have h2 : pt (pt (swapOff A)) = swapOff A := rfl
  have h3 : ∀ i, gain A (u i) = gain A 1 + (u i - 1) • pt (swapOff A) := by
    intro i
    simp only [gain, sub_smul, one_smul]
    abel
  simp_rw [h3]
  refine grouped_certificate (P := fun _ => gain A 1) (Q := fun _ => diffProj A)
    (K := fun _ => pt (swapOff A)) (fun _ => base_pos) (fun _ => diff_pos)
    (fun _ => ppt_base) ?_ ?_ (fun i => sub_nonneg.mpr (hu i)) ?_
  · intro i
    rw [h1,h2]
    simpa using swap_gram (A := A) 1 (by simp) (by simp)
  · intro i
    rw [h1,h2]
    simpa [sub_eq_add_neg] using swap_gram (A := A) (-1) (by simp) (by simp)
  · simpa only [add_sub_cancel] using h


end AllOnes

def form (J : PairMat A B) (x : A → ℂ) (y : B → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, star (x i * y j) * (J (i,j) (k,l) * (x k * y l))

def BlockPositive (J : PairMat A B) : Prop :=
  ∀ x y, 0 ≤ form J x y

lemma psd_block {J : PairMat A B} (h : J.PosSemidef) : BlockPositive J := by
  intro x y
  have hp := h.dotProduct_mulVec_nonneg (fun z => x z.1 * y z.2)
  simpa [form, dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum] using hp

lemma transpose_form (J : PairMat A B) (x : A → ℂ) (y : B → ℂ) :
    form (pt J) x y = form J x (star y) := by
  unfold form
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j k => ∑ l,
    star (x i * star y j) * (J (i,j) (k,l) * (x k * star y l)))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  simp [pt]
  ring

theorem decomp_block {J : PairMat A B} (h : Decomp J) : BlockPositive J := by
  obtain ⟨X,Y,hx,hy,rfl⟩ := h
  intro x y
  have eq : form (X + pt Y) x y = form X x y + form (pt Y) x y := by
    simp [form, add_mul, mul_add, Finset.sum_add_distrib]
  rw [eq, transpose_form]
  exact add_nonneg (psd_block hx _ _) (psd_block hy _ _)


section Witness
variable [DecidableEq A]

def spike (x : A) : A → ℂ := fun i => if i = x then 1 else 0

set_option maxHeartbeats 800000 in
lemma four_terms (J : PairMat A A) (x y : A) :
    form J (spike x + spike y) (spike x - spike y) =
      J (x,x) (x,x) - J (x,x) (x,y) + J (x,x) (y,x) - J (x,x) (y,y)
      - (J (x,y) (x,x) - J (x,y) (x,y) + J (x,y) (y,x) - J (x,y) (y,y))
      + (J (y,x) (x,x) - J (y,x) (x,y) + J (y,x) (y,x) - J (y,x) (y,y))
      - (J (y,y) (x,x) - J (y,y) (x,y) + J (y,y) (y,x) - J (y,y) (y,y)) := by
  have aux (i j : A) : star (spike i j) = spike i j := by
    unfold spike
    split <;> simp
  simp only [form, Pi.add_apply, Pi.sub_apply, star_mul, star_add, star_sub, aux,
    add_mul, mul_add, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [spike, ite_mul, mul_ite, Finset.sum_ite_irrel]
  ring

omit [Fintype A] in
lemma gain_entry (x y z t : A) (v : ℝ) :
    gain A v (x,y) (z,t) =
    if x = z ∧ y = t then 1 else if x = y ∧ z = t then (v:ℂ) else 0 := by
  simp [gain, Matrix.one_apply, pt, swapOff, diffProj, diagonal_apply, Complex.real_smul]
  split_ifs <;> grind


variable [DecidableEq I]

lemma necessary [Nontrivial A] [Nonempty I] (u : I → ℝ)
    (h : BlockPositive (grouped fun i => gain A (u i))) :
    ∏ i, u i ≤ 2 := by
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne A
  have hv := h (spike (fun _ => a) + spike (fun _ => b))
    (spike (fun _ => a) - spike (fun _ => b))
  rw [four_terms] at hv
  simp [grouped, gain_entry, hab, Ne.symm hab] at hv
  have hs := hv.1
  simp [← Complex.ofReal_prod] at hs
  linarith

theorem gain_iff (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    [Nonempty I] {u : I → ℝ} (hu : ∀ i, 1 ≤ u i) :
    (BlockPositive (grouped fun i => gain A (u i)) ↔ ∏ i, u i ≤ 2) ∧
    (Decomp (grouped fun i => gain A (u i)) ↔ ∏ i, u i ≤ 2) :=
  ⟨⟨necessary u, fun h => decomp_block (gain_decomp A hu h)⟩,
   ⟨fun h => necessary u (decomp_block h), gain_decomp A hu⟩⟩

end Witness

end Threshold

#print axioms Threshold.grouped_certificate
#print axioms Threshold.gain_iff
