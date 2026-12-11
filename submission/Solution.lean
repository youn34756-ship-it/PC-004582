import Mathlib

open MeasureTheory
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Elementwise

noncomputable section

namespace PhysicsCommons.DualUnitary

abbrev LocalUnitary (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

/-- A gate index labels two physical sites. -/
abbrev Gate (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

instance (d : ℕ) : CompactSpace (LocalUnitary d) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℂ) 1).of_isClosed_subset
  · change IsClosed {U : Matrix (Fin d) (Fin d) ℂ | U ∈ Matrix.unitaryGroup (Fin d) ℂ}
    simp only [Matrix.mem_unitaryGroup_iff]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  · intro U hU
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entrywise_sup_norm_bound_of_unitary hU

/-- Haar measure normalized on the whole compact group of local unitaries. -/
def localHaar (d : ℕ) : Measure (LocalUnitary d) :=
  Measure.haarMeasure
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by simpa only [interior_univ] using Set.univ_nonempty }

instance (d : ℕ) : IsProbabilityMeasure (localHaar d) :=
  ⟨Measure.haarMeasure_self⟩

abbrev GateParameters (d : ℕ) :=
  ((LocalUnitary d × LocalUnitary d) × (LocalUnitary d × LocalUnitary d)) × ℝ

def parameterMeasure (d : ℕ) : Measure (GateParameters d) :=
  let pair := (localHaar d).prod (localHaar d)
  (pair.prod pair).prod (volume.restrict (Set.Ico (0 : ℝ) (8 * Real.pi)))

/-- The diagonal entries of the spin-(d-1)/2 generator in the weight basis. -/
def spinWeight {d : ℕ} (i : Fin d) : ℝ :=
  (i.val : ℝ) - ((d : ℝ) - 1) / 2

/-- SWAP composed with the diagonal interaction exp(i J S₃ ⊗ S₃). -/
def phasedSwap (d : ℕ) (J : ℝ) : Gate d :=
  fun a b => if a = b.swap then
    Complex.exp (Complex.I * (↑(J * spinWeight b.1 * spinWeight b.2) : ℂ))
  else 0

def familyGate {d : ℕ} (p : GateParameters d) : Gate d :=
  Matrix.kronecker p.1.1.1.val p.1.1.2.val * phasedSwap d p.2 *
    Matrix.kronecker p.1.2.1.val p.1.2.2.val

/-- One folded wire carries the two indices of a local matrix unit. -/
abbrev Wire (d : ℕ) := Fin d × Fin d

abbrev Boundary (d x : ℕ) := Fin (2 * x) → Wire d

/-- The coefficient of the Hilbert–Schmidt normalized identity on a folded wire. -/
def identityState {d : ℕ} (a : Wire d) : ℂ :=
  if a.1 = a.2 then (Real.sqrt (d : ℝ) : ℂ)⁻¹ else 0

/-- The doubled gate W = U† ⊗ conjugate(U†), with the indices grouped by site. -/
def foldedGate {d : ℕ} (U : Gate d) (a b c e : Wire d) : ℂ :=
  conj (U (c.1, e.1) (a.1, b.1)) * U (c.2, e.2) (a.2, b.2)

inductive Direction
  | row
  | column

/-- Contract the horizontal bonds in the two strips, reading the open legs south to north.
The first x vertices precede the fold, and the final x follow it. -/
def transferMatrix {d x : ℕ} (direction : Direction) (U : Gate d) :
    Matrix (Boundary d x) (Boundary d x) ℂ :=
  fun north south =>
    ∑ b : Fin (2 * x + 1) → Wire d,
      identityState (b 0) * identityState (b (Fin.last (2 * x))) *
        ∏ i : Fin (2 * x),
          let n := north i
          let s := south i
          let w := b i.castSucc
          let e := b i.succ
          match direction with
          | .row =>
              if i.val < x then conj (foldedGate U e n s w) else foldedGate U w n s e
          | .column =>
              if i.val < x then foldedGate U n e w s else conj (foldedGate U n w e s)

/-- The unnormalized rainbow with k inner mirror pairs and outer identity factors. -/
def pairingVector (d x : ℕ) (k : Fin (x + 1)) (a : Boundary d x) : ℂ :=
  ∏ i : Fin x,
    let l := a ⟨i.val, by have := i.isLt; omega⟩
    let r := a ⟨2 * x - 1 - i.val, by have := i.isLt; omega⟩
    if x - k.val ≤ i.val then (if l = r then 1 else 0)
    else (if l.1 = l.2 ∧ r.1 = r.2 then 1 else 0)

def pairingSpace (d x : ℕ) : Submodule ℂ (Boundary d x → ℂ) :=
  Submodule.span ℂ (Set.range (pairingVector d x))

/-- The nonzero peripheral eigenvectors are exactly the nonzero pairing vectors
and their linear combinations, all at eigenvalue one. -/
def hasOnlyPairingEigenvectors {d x : ℕ}
    (T : Matrix (Boundary d x) (Boundary d x) ℂ) : Prop :=
  ∀ (z : ℂ) (v : Boundary d x → ℂ), v ≠ 0 →
    ((‖z‖ = 1 ∧ T.mulVec v = z • v) ↔ (z = 1 ∧ v ∈ pairingSpace d x))

end PhysicsCommons.DualUnitary

/- A finite-field certificate that reduced memory words cannot act as scalars. -/
namespace PC004582

open Matrix
open scoped BigOperators Matrix

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

inductive Letter
  | phase | phaseInv | rotation | rotationInv
  deriving DecidableEq

def Letter.inverse : Letter → Letter
  | .phase => .phaseInv
  | .phaseInv => .phase
  | .rotation => .rotationInv
  | .rotationInv => .rotation

def Reduced : List Letter → Prop
  | [] => True
  | [_] => True
  | a :: b :: tail => a.inverse ≠ b ∧ Reduced (b :: tail)

def residueColumn : Letter → Fin 2 → ZMod 5
  | .phase => ![0, 2]
  | .phaseInv => ![2, 0]
  | .rotation => ![1, 3]
  | .rotationInv => ![1, 2]

def residueRow : Letter → Fin 2 → ZMod 5
  | .phase => ![0, 1]
  | .phaseInv => ![1, 0]
  | .rotation => ![1, 2]
  | .rotationInv => ![1, 3]

def residueGenerator (a : Letter) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  vecMulVec (residueColumn a) (residueRow a)

private theorem residue_coupling_ne_zero (a b : Letter) (h : a.inverse ≠ b) :
    residueRow a ⬝ᵥ residueColumn b ≠ 0 := by
  cases a <;> cases b <;> first | exact (h rfl).elim | decide

private theorem residue_outer_ne_zero (a b : Letter) (c : ZMod 5) (hc : c ≠ 0) :
    c • vecMulVec (residueColumn a) (residueRow b) ≠ (0 : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
  have hu (a : Letter) : ∃ i, residueColumn a i ≠ 0 := by cases a <;> decide
  have hv (b : Letter) : ∃ j, residueRow b j ≠ 0 := by cases b <;> decide
  obtain ⟨i, hi⟩ := hu a
  obtain ⟨j, hj⟩ := hv b
  intro hz
  exact mul_ne_zero hc (mul_ne_zero hi hj) (congrFun (congrFun hz i) j)

private theorem residue_product_shape (a : Letter) (rest : List Letter) (h : Reduced (a :: rest)) :
    ∃ b : Letter, ∃ c : ZMod 5, c ≠ 0 ∧
      ((a :: rest).map residueGenerator).prod = c • vecMulVec (residueColumn a) (residueRow b) := by
  induction rest generalizing a with
  | nil => exact ⟨a, 1, by decide, by simp [residueGenerator]⟩
  | cons b w ih =>
    obtain ⟨hab, hbw⟩ := h
    obtain ⟨l, c, hc, hprod⟩ := ih b hbw
    let coefficient := residueRow a ⬝ᵥ residueColumn b
    refine ⟨l, c * coefficient, mul_ne_zero hc (residue_coupling_ne_zero a b hab), ?_⟩
    change residueGenerator a * ((b :: w).map residueGenerator).prod = _
    rw [hprod, Matrix.mul_smul, residueGenerator, vecMulVec_mul_vecMulVec]
    ext i j
    simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, coefficient]
    ring

theorem reduced_residue_word_not_scalar (a : Letter) (rest : List Letter) (h : Reduced (a :: rest))
    (z : ZMod 5) : ((a :: rest).map residueGenerator).prod ≠ z • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
  obtain ⟨b, c, hc, he⟩ := residue_product_shape a rest h
  rw [he]
  intro hz
  have hd := congrArg Matrix.det hz
  have hzdet : Matrix.det (c • vecMulVec (residueColumn a) (residueRow b)) = 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    ring
  have hdet : Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) = z ^ 2 := by
    simp
  rw [hzdet, hdet] at hd
  have hz₀ : z = 0 := by
    by_contra hz'
    exact pow_ne_zero 2 hz' hd.symm
  exact residue_outer_ne_zero a b c hc (by simpa [hz₀] using hz)

private def gaussianGenerator (a : Letter) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  match a with
  | .phase => !![⟨1, 2⟩, 0; 0, ⟨1, -2⟩]
  | .phaseInv => !![⟨1, -2⟩, 0; 0, ⟨1, 2⟩]
  | .rotation => !![1, 2; -2, 1]
  | .rotationInv => !![1, -2; 2, 1]

private def gaussianResidue : GaussianInt →+* ZMod 5 := Zsqrtd.lift ⟨2, by decide⟩

private theorem gaussianGenerator_residue (a : Letter) :
    gaussianResidue.mapMatrix (gaussianGenerator a) = residueGenerator a := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

def complexGenerator (a : Letter) : Matrix (Fin 2) (Fin 2) ℂ :=
  GaussianInt.toComplex.mapMatrix (gaussianGenerator a)

theorem reduced_complex_word_not_scalar (a : Letter) (rest : List Letter) (h : Reduced (a :: rest))
    (z : ℂ) : ((a :: rest).map complexGenerator).prod ≠ z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro hz
  let W := ((a :: rest).map gaussianGenerator).prod
  have hw : GaussianInt.toComplex.mapMatrix W = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [show W = ((a :: rest).map gaussianGenerator).prod from rfl, map_list_prod, List.map_map]
    exact hz
  have hzdiag : (W 0 0 : ℂ) = z := by
    have hh := congrFun (congrFun hw 0) 0
    simpa [Matrix.one_apply] using hh
  have he : W = W 0 0 • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
    apply Matrix.ext
    intro i j
    apply GaussianInt.toComplex_inj.mp
    have hh := congrFun (congrFun hw i) j
    by_cases hij : i = j
    · subst j
      simpa [Matrix.one_apply, hzdiag] using hh
    · simpa [Matrix.one_apply, hij] using hh
  have hres : gaussianResidue.mapMatrix W =
      gaussianResidue (W 0 0) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
    conv_lhs => rw [he]
    ext i j
    by_cases hij : i = j <;> simp [RingHom.mapMatrix_apply, hij]
  exact reduced_residue_word_not_scalar a rest h _ (by
    simpa only [W, map_list_prod, List.map_map, Function.comp_def, gaussianGenerator_residue] using hres)

private theorem gaussianGenerator_mul_inverse (a : Letter) :
    gaussianGenerator a * gaussianGenerator a.inverse = (5 : GaussianInt) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
  cases a <;> decide

private theorem complexGenerator_mul_inverse (a : Letter) :
    complexGenerator a * complexGenerator a.inverse = (5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := congrArg GaussianInt.toComplex.mapMatrix (gaussianGenerator_mul_inverse a)
  rw [map_mul] at h
  have hfive : GaussianInt.toComplex (5 : GaussianInt) = (5 : ℂ) := map_natCast GaussianInt.toComplex 5
  calc
    _ = GaussianInt.toComplex.mapMatrix (5 • (1 : Matrix (Fin 2) (Fin 2) GaussianInt)) := h
    _ = _ := by
      ext i j
      by_cases hij : i = j <;> simp [RingHom.mapMatrix_apply, hij, hfive]

noncomputable def unitGenerator (a : Letter) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ • complexGenerator a

theorem unitGenerator_mul_inverse (a : Letter) : unitGenerator a * unitGenerator a.inverse = 1 := by
  let w : ℂ := (Real.sqrt 5 : ℝ)
  have hw : w ^ 2 = 5 := by
    dsimp [w]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h0 : w ≠ 0 := by intro hz; simp [hz] at hw
  have he : w⁻¹ * w⁻¹ * 5 = 1 := by field_simp; simpa only [pow_two] using hw.symm
  change (w⁻¹ • complexGenerator a) * (w⁻¹ • complexGenerator a.inverse) = _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, complexGenerator_mul_inverse, smul_smul, he, one_smul]

private theorem unitGenerator_prod (word : List Letter) :
    (word.map unitGenerator).prod = (((Real.sqrt 5 : ℝ) : ℂ)⁻¹) ^ word.length • (word.map complexGenerator).prod := by
  induction word with
  | nil => simp
  | cons a word ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, unitGenerator,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']
    rw [mul_comm]

theorem reduced_unit_word_not_scalar (a : Letter) (rest : List Letter) (h : Reduced (a :: rest))
    (z : ℂ) : ((a :: rest).map unitGenerator).prod ≠ z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro hz
  rw [unitGenerator_prod] at hz
  let c : ℂ := (((Real.sqrt 5 : ℝ) : ℂ)⁻¹) ^ (a :: rest).length
  have h0 : c ≠ 0 := pow_ne_zero _ (inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne'))
  have hp := congrArg (c⁻¹ • ·) hz
  change c⁻¹ • (c • ((a :: rest).map complexGenerator).prod) = c⁻¹ • (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) at hp
  simp only [smul_smul, inv_mul_cancel₀ h0, one_smul] at hp
  exact reduced_complex_word_not_scalar a rest h _ hp

end PC004582

#print axioms PC004582.reduced_residue_word_not_scalar
#print axioms PC004582.reduced_complex_word_not_scalar
#print axioms PC004582.reduced_unit_word_not_scalar

/- The equal-memory support singles out suffixes of the mirror-pair projectors. -/
namespace PC004582

noncomputable section

open scoped BigOperators Classical

abbrev PairLabels (d x : ℕ) := Fin x → Fin d × Fin d

def difference {d : ℕ} (p : Fin d × Fin d) : ℤ := (p.1.val : ℤ) - p.2.val

def EchoPatternEq {d x : ℕ} (p q : PairLabels d x) : Prop :=
  (∀ i, difference (p i) = difference (q i)) ∧
    ∀ i j : Fin x, i < j → (p j).1 ≠ (p j).2 → p i = q i

def IsSuffix {x : ℕ} (S : Finset (Fin x)) : Prop :=
  ∀ i ∈ S, ∀ j, i < j → j ∈ S

def echoFactor {d x : ℕ} (S : Finset (Fin x)) (p q : PairLabels d x) (i : Fin x) : ℂ :=
  if i ∈ S then
    if (p i).1 = (p i).2 ∧ (q i).1 = (q i).2 then (d : ℂ)⁻¹ else 0
  else if p i = q i then 1 else 0

def pairingProduct {d x : ℕ} (S : Finset (Fin x)) : Matrix (PairLabels d x) (PairLabels d x) ℂ :=
  fun p q => ∏ i, echoFactor S p q i

def EchoSupported {d x : ℕ} (M : Matrix (PairLabels d x) (PairLabels d x) ℂ) : Prop :=
  ∀ p q, ¬EchoPatternEq p q → M p q = 0

theorem pairingProduct_echoSupported {d x : ℕ} {S : Finset (Fin x)} (hS : IsSuffix S) :
    EchoSupported (pairingProduct (d := d) S) := by
  intro p q hneq
  by_contra hpq
  have hf (i : Fin x) : echoFactor S p q i ≠ 0 := by
    intro hi
    exact hpq (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hd (i : Fin x) (hi : i ∈ S) : (p i).1 = (p i).2 ∧ (q i).1 = (q i).2 := by
    by_contra hne
    exact hf i (by simp [echoFactor, hi, hne])
  have he (i : Fin x) (hi : i ∉ S) : p i = q i := by
    by_contra hne
    exact hf i (by simp [echoFactor, hi, hne])
  apply hneq
  constructor
  · intro i
    by_cases hi : i ∈ S
    · obtain ⟨hp, hq⟩ := hd i hi
      simp only [difference, hp, hq, sub_self]
    · rw [he i hi]
  · intro i j hij hj
    apply he i
    exact fun hi => hj (hd j (hS i hi j hij)).1

private def testRow {d x : ℕ} (hd : 2 ≤ d) (S : Finset (Fin x)) : PairLabels d x :=
  let zero : Fin d := ⟨0, by omega⟩
  let one : Fin d := ⟨1, by omega⟩
  fun i => if i ∈ S then (zero, zero) else (zero, one)

private def testColumn {d x : ℕ} (hd : 2 ≤ d) (S : Finset (Fin x)) : PairLabels d x :=
  let zero : Fin d := ⟨0, by omega⟩
  let one : Fin d := ⟨1, by omega⟩
  fun i => if i ∈ S then (one, one) else (zero, one)

private theorem test_entry {d x : ℕ} (hd : 2 ≤ d) (S T : Finset (Fin x)) :
    pairingProduct T (testRow hd S) (testColumn hd S) = if T = S then ((d : ℂ)⁻¹) ^ S.card else 0 := by
  classical
  by_cases h : T = S
  · subst T
    rw [ite_eq_left rfl]
    change (∏ i, echoFactor S (testRow hd S) (testColumn hd S) i) = _
    have hf (i : Fin x) : echoFactor S (testRow hd S) (testColumn hd S) i =
        if i ∈ S then (d : ℂ)⁻¹ else 1 := by
      by_cases hi : i ∈ S <;> simp [echoFactor, testRow, testColumn, hi]
    simp only [hf]
    rw [← Finset.prod_filter]
    simp
  · rw [ite_eq_right h]
    by_cases hST : S ⊆ T
    · have hTS : ¬T ⊆ S := fun hTS => h (Finset.Subset.antisymm hTS hST)
      obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hTS
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [echoFactor, testRow, testColumn, hiS, hiT]
    · obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hST
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [echoFactor, testRow, testColumn, hiS, hiT]

theorem nonsuffix_coefficients_zero {d x : ℕ} (hd : 2 ≤ d) (c : Finset (Fin x) → ℂ)
    (h : EchoSupported (∑ T, c T • pairingProduct (d := d) T))
    (S : Finset (Fin x)) (hS : ¬IsSuffix S) : c S = 0 := by
  classical
  obtain ⟨i, hi, j, hij, hj⟩ : ∃ i ∈ S, ∃ j, i < j ∧ j ∉ S := by
    by_contra! hn
    exact hS hn
  let p := testRow hd S
  let q := testColumn hd S
  have hpq : ¬EchoPatternEq p q := by
    intro he
    have hdist : (p j).1 ≠ (p j).2 := by
      change (testRow hd S j).1 ≠ (testRow hd S j).2
      simp [testRow, hj]
    have hsame := congrArg Prod.fst (he.2 i j hij hdist)
    simp [p, q, testRow, testColumn, hi] at hsame
  have hz := h p q hpq
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, p, q, test_entry hd S] at hz
  have he : (∑ T : Finset (Fin x), c T * if T = S then ((d : ℂ)⁻¹) ^ S.card else 0) =
      c S * ((d : ℂ)⁻¹) ^ S.card := by
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hT
      rw [ite_eq_right hT, mul_zero]
    · simp
  rw [he] at hz
  have hd₀ : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (inv_ne_zero hd₀))

end

end PC004582

#print axioms PC004582.nonsuffix_coefficients_zero
#print axioms PC004582.pairingProduct_echoSupported

/- Equality in Hilbert–Schmidt contraction confines peripheral eigenoperators to the
   entries on which the memory overlap is one. -/
namespace PC004582

noncomputable section

open scoped BigOperators Classical

abbrev Operators (I : Type*) := Matrix I I ℂ

def hsSquared {I : Type*} [Fintype I] (X : Operators I) : ℝ :=
  ∑ p : I × I, ‖X p.1 p.2‖ ^ 2

def dephase {I : Type*} (g : Operators I) (X : Operators I) : Operators I :=
  fun i j => g i j * X i j

private theorem hsSquared_smul {I : Type*} [Fintype I] {z : ℂ} (hz : ‖z‖ = 1)
    (X : Operators I) : hsSquared (z • X) = hsSquared X := by
  unfold hsSquared
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, hz, one_mul]

private theorem norm_square_defect_nonneg {a b : ℂ} (ha : ‖a‖ ≤ 1) :
    0 ≤ ‖b‖ ^ 2 - ‖a * b‖ ^ 2 := by
  rw [sub_nonneg, norm_mul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (norm_nonneg b)) 2

private theorem norm_square_defect_pos {a b : ℂ} (ha : ‖a‖ < 1) (hb : b ≠ 0) :
    0 < ‖b‖ ^ 2 - ‖a * b‖ ^ 2 := by
  have hb' := norm_pos_iff.mpr hb
  rw [sub_pos, norm_mul]
  exact pow_lt_pow_left₀ (by simpa only [one_mul] using mul_lt_mul_of_pos_right ha hb')
    (mul_nonneg (norm_nonneg _) hb'.le) two_ne_zero

theorem dephase_eq_of_hsSquared_eq {I : Type*} [Fintype I] (P : I → I → Prop)
    (g X : Operators I) (hg : ∀ i j, ‖g i j‖ ≤ 1)
    (hgood : ∀ i j, P i j → g i j = 1) (hbad : ∀ i j, ¬P i j → ‖g i j‖ < 1)
    (h : hsSquared (dephase g X) = hsSquared X) :
    dephase g X = X ∧ ∀ i j, ¬P i j → X i j = 0 := by
  let defect (p : I × I) := ‖X p.1 p.2‖ ^ 2 - ‖g p.1 p.2 * X p.1 p.2‖ ^ 2
  have hsum : ∑ p, defect p = 0 := by
    unfold defect
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h.symm
  have hnonneg (p : I × I) : 0 ≤ defect p := norm_square_defect_nonneg (hg p.1 p.2)
  have hzero (i j : I) (hij : ¬P i j) : X i j = 0 := by
    by_contra! hX
    have hlt : 0 < defect (i, j) := norm_square_defect_pos (hbad i j hij) hX
    have hle : defect (i, j) ≤ ∑ p, defect p :=
      Finset.single_le_sum (fun p _ => hnonneg p) (Finset.mem_univ (i, j))
    exact hlt.not_ge (hsum ▸ hle)
  refine ⟨?_, hzero⟩
  ext i j
  by_cases hij : P i j
  · simp only [dephase, hgood i j hij, one_mul]
  · simp only [dephase, hzero i j hij, mul_zero]

theorem peripheral_dephasing_eq {I : Type*} [Fintype I] (P : I → I → Prop)
    (g : Operators I) (rot : Operators I → Operators I) (hrot : ∀ X, hsSquared (rot X) = hsSquared X)
    (hg : ∀ i j, ‖g i j‖ ≤ 1) (hgood : ∀ i j, P i j → g i j = 1)
    (hbad : ∀ i j, ¬P i j → ‖g i j‖ < 1)
    (X : Operators I) (z : ℂ) (hz : ‖z‖ = 1) (hX : dephase g (rot X) = z • X) :
    rot X = z • X ∧ ∀ i j, ¬P i j → X i j = 0 := by
  have heq : hsSquared (dephase g (rot X)) = hsSquared (rot X) := by
    rw [hX, hrot, hsSquared_smul hz]
  obtain ⟨he, hs⟩ := dephase_eq_of_hsSquared_eq P g (rot X) hg hgood hbad heq
  have hrotate := he.symm.trans hX
  refine ⟨hrotate, fun i j hij => ?_⟩
  have hv := congrFun (congrFun hrotate i) j
  rw [hs i j hij] at hv
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
  exact (mul_eq_zero.mp hv.symm).resolve_left hz₀

end

end PC004582

#print axioms PC004582.peripheral_dephasing_eq

/- The two registered row vertices and the relation between the row and column strips. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary
open scoped BigOperators ComplexConjugate Matrix Classical

def reflectGate {d : ℕ} (U : Gate d) : Gate d := fun a b => conj (U a.swap b.swap)

theorem column_transfer_eq_row_reflect {d x : ℕ} (U : Gate d) :
    transferMatrix (x := x) .column U = transferMatrix (x := x) .row (reflectGate U) := by
  ext north south
  unfold transferMatrix
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i.val < x <;> simp [hi, foldedGate, reflectGate, mul_comm]

def twoSitePhase {d : ℕ} (J : ℝ) (p : Fin d × Fin d) : ℂ :=
  Complex.exp (Complex.I * (↑(J * spinWeight p.1 * spinWeight p.2) : ℂ))

abbrev phaseDiagonal (d : ℕ) (J : ℝ) : Gate d := Matrix.diagonal (twoSitePhase J)

private theorem mul_phasedSwap_apply {d : ℕ} (M : Gate d) (J : ℝ) (a b : Fin d × Fin d) :
    (M * phasedSwap d J) a b = M a b.swap * twoSitePhase J b := by
  rw [Matrix.mul_apply]
  simp [phasedSwap, twoSitePhase, mul_ite]

private theorem familyGate_apply {d : ℕ} (p : GateParameters d) (a b : Fin d × Fin d) :
    familyGate p a b = ∑ k : Fin d × Fin d,
      p.1.1.1.val a.1 k.2 * p.1.1.2.val a.2 k.1 * twoSitePhase p.2 k *
        (p.1.2.1.val k.1 b.1 * p.1.2.2.val k.2 b.2) := by
  unfold familyGate
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_phasedSwap_apply]
  rfl

def leftRowVertex {d : ℕ} (U : Gate d) : Gate d := fun a b => U b.swap a

def rightRowVertex {d : ℕ} (U : Gate d) : Gate d := fun a b => conj (U (b.2, a.1) (b.1, a.2))

theorem leftRowVertex_familyGate {d : ℕ} (p : GateParameters d) :
    leftRowVertex (familyGate p) =
      Matrix.kronecker p.1.2.1.valᵀ p.1.2.2.valᵀ * phaseDiagonal d p.2 *
        Matrix.kronecker p.1.1.2.valᵀ p.1.1.1.valᵀ := by
  ext a b
  rw [leftRowVertex, familyGate_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rcases a with ⟨a₀, a₁⟩
  rcases b with ⟨b₀, b₁⟩
  rcases k with ⟨k₀, k₁⟩
  simp only [phaseDiagonal, Matrix.mul_diagonal, Prod.fst_swap, Prod.snd_swap]
  change _ = ((p.1.2.1.val k₀ a₀ * p.1.2.2.val k₁ a₁) * twoSitePhase p.2 (k₀, k₁)) *
    (p.1.1.2.val b₀ k₀ * p.1.1.1.val b₁ k₁)
  ring

theorem rightRowVertex_familyGate {d : ℕ} (p : GateParameters d) :
    rightRowVertex (familyGate p) =
      Matrix.kronecker (p.1.1.2.val.map conj) p.1.2.2.valᴴ *
        Matrix.diagonal (fun k => conj (twoSitePhase p.2 k)) *
        Matrix.kronecker (p.1.2.1.val.map conj) p.1.1.1.valᴴ := by
  ext a b
  rw [rightRowVertex, familyGate_apply, map_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rcases a with ⟨a₀, a₁⟩
  rcases b with ⟨b₀, b₁⟩
  rcases k with ⟨k₀, k₁⟩
  simp only [Matrix.mul_diagonal, map_mul]
  change _ = ((conj (p.1.1.2.val a₀ k₀) * conj (p.1.2.2.val k₁ a₁)) * conj (twoSitePhase p.2 (k₀, k₁))) *
    (conj (p.1.2.1.val k₀ b₀) * conj (p.1.1.1.val b₁ k₁))
  ring

def conjugateLocal {d : ℕ} (U : LocalUnitary d) : LocalUnitary d :=
  ⟨U.val.map conj, Matrix.map_star_mem_unitaryGroup_iff.mpr U.property⟩

def reflectParameters {d : ℕ} (p : GateParameters d) : GateParameters d :=
  (((conjugateLocal p.1.1.2, conjugateLocal p.1.1.1),
    (conjugateLocal p.1.2.2, conjugateLocal p.1.2.1)), -p.2)

private theorem conj_twoSitePhase_swap {d : ℕ} (J : ℝ) (k : Fin d × Fin d) :
    conj (twoSitePhase J k.swap) = twoSitePhase (-J) k := by
  unfold twoSitePhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Prod.fst_swap, Prod.snd_swap]
  push_cast
  ring

theorem reflectGate_familyGate {d : ℕ} (p : GateParameters d) :
    reflectGate (familyGate p) = familyGate (reflectParameters p) := by
  ext a b
  rw [reflectGate, familyGate_apply, map_sum, familyGate_apply]
  refine Fintype.sum_equiv (Equiv.prodComm (Fin d) (Fin d)) _ _ ?_
  intro k
  change conj (p.1.1.1.val a.2 k.2 * p.1.1.2.val a.1 k.1 * twoSitePhase p.2 k *
      (p.1.2.1.val k.1 b.2 * p.1.2.2.val k.2 b.1)) =
    conj (p.1.1.2.val a.1 k.1) * conj (p.1.1.1.val a.2 k.2) * twoSitePhase (-p.2) k.swap *
      (conj (p.1.2.2.val k.2 b.1) * conj (p.1.2.1.val k.1 b.2))
  have h := conj_twoSitePhase_swap p.2 k.swap
  simp only [Prod.swap_swap] at h
  rw [map_mul, map_mul, map_mul, map_mul, h]
  ring

end

end PC004582

#print axioms PC004582.column_transfer_eq_row_reflect
#print axioms PC004582.leftRowVertex_familyGate
#print axioms PC004582.rightRowVertex_familyGate
#print axioms PC004582.reflectGate_familyGate

/- The overlap of unitary memory branches has modulus one exactly on projective matches. -/
namespace PC004582

noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace Classical

private def memoryVector {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : EuclideanSpace ℂ (Fin d × Fin d) :=
  WithLp.toLp 2 fun p => M p.2 p.1

private theorem memoryVector_inner {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℂ) :
    ⟪memoryVector M, memoryVector N⟫_ℂ = (Mᴴ * N).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  change _ = (Mᴴ * N) i i
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [memoryVector, WithLp.ofLp_toLp, RCLike.inner_apply, Matrix.conjTranspose_apply, Complex.star_def]
  exact mul_comm _ _

private theorem memoryVector_norm_sq {d : ℕ} (M : Matrix.unitaryGroup (Fin d) ℂ) :
    ‖memoryVector M.val‖ ^ 2 = (d : ℝ) := by
  have hu : M.valᴴ * M.val = 1 := Matrix.mem_unitaryGroup_iff'.mp M.property
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), memoryVector_inner, hu]
  simp

def memoryOverlap {d : ℕ} (M N : Matrix.unitaryGroup (Fin d) ℂ) : ℂ := (N.valᴴ * M.val).trace / d

private theorem memoryVector_mul_norm {d : ℕ} (M N : Matrix.unitaryGroup (Fin d) ℂ) :
    ‖memoryVector N.val‖ * ‖memoryVector M.val‖ = (d : ℝ) := by
  have h₁ := memoryVector_norm_sq M
  have h₂ := memoryVector_norm_sq N
  have he : ‖memoryVector N.val‖ = ‖memoryVector M.val‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h₂.trans h₁.symm)
  rw [he, ← pow_two, h₁]

theorem norm_memoryOverlap_le {d : ℕ} (hd : 0 < d) (M N : Matrix.unitaryGroup (Fin d) ℂ) :
    ‖memoryOverlap M N‖ ≤ 1 := by
  unfold memoryOverlap
  rw [norm_div, Complex.norm_natCast, ← memoryVector_inner, div_le_one (by exact_mod_cast hd)]
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (memoryVector_mul_norm M N)

theorem memoryOverlap_self {d : ℕ} (hd : 0 < d) (M : Matrix.unitaryGroup (Fin d) ℂ) :
    memoryOverlap M M = 1 := by
  have hd₀ : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hu : M.valᴴ * M.val = 1 := Matrix.mem_unitaryGroup_iff'.mp M.property
  simp [memoryOverlap, hu, hd₀]

theorem norm_memoryOverlap_eq_one_imp_scalar {d : ℕ} (hd : 0 < d) (M N : Matrix.unitaryGroup (Fin d) ℂ)
    (h : ‖memoryOverlap M N‖ = 1) : ∃ c : ℂ, c ≠ 0 ∧ M.val = c • N.val := by
  have hpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hnorm (U : Matrix.unitaryGroup (Fin d) ℂ) : memoryVector U.val ≠ 0 := by
    intro hz
    have hu := memoryVector_norm_sq U
    rw [hz, norm_zero, zero_pow (by decide)] at hu
    exact hpos.ne' hu.symm
  unfold memoryOverlap at h
  rw [norm_div, Complex.norm_natCast, ← memoryVector_inner] at h
  have he := (div_eq_iff (by exact_mod_cast hd.ne')).mp h
  rw [one_mul, ← memoryVector_mul_norm M N] at he
  obtain ⟨c, hc, hvec⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) (hnorm N) (hnorm M)).mp he
  refine ⟨c, hc, ?_⟩
  ext i j
  exact congrArg (fun v : EuclideanSpace ℂ (Fin d × Fin d) => v (j, i)) hvec

end

end PC004582

#print axioms PC004582.norm_memoryOverlap_eq_one_imp_scalar

/- The spectral conclusion assembled from the overlap and local commutant conditions. -/
namespace PC004582

noncomputable section

open scoped BigOperators Classical

def suffixSpace (d x : ℕ) : Submodule ℂ (Operators (PairLabels d x)) :=
  Submodule.span ℂ {P | ∃ S : Finset (Fin x), IsSuffix S ∧ P = pairingProduct S}

private def dephaseLinear {I : Type*} (g : Operators I) : Operators I →ₗ[ℂ] Operators I where
  toFun := dephase g
  map_add' X Y := by ext i j; exact mul_add (g i j) (X i j) (Y i j)
  map_smul' c X := by
    ext i j
    change g i j * (c * X i j) = c * (g i j * X i j)
    ring

private theorem dephase_pairingProduct {d x : ℕ} (g : Operators (PairLabels d x))
    (hgood : ∀ i j, EchoPatternEq i j → g i j = 1) (S : Finset (Fin x)) (hS : IsSuffix S) :
    dephase g (pairingProduct S) = pairingProduct S := by
  have hs := pairingProduct_echoSupported (d := d) hS
  ext i j
  by_cases hp : EchoPatternEq i j
  · simp only [dephase, hgood i j hp, one_mul]
  · simp only [dephase, hs i j hp, mul_zero]

private theorem map_fixes_suffixSpace {d x : ℕ} (f : Operators (PairLabels d x) →ₗ[ℂ] Operators (PairLabels d x))
    (hf : ∀ S : Finset (Fin x), IsSuffix S → f (pairingProduct S) = pairingProduct S)
    {X : Operators (PairLabels d x)} (hX : X ∈ suffixSpace d x) : f X = X := by
  have hsub : suffixSpace d x ≤ LinearMap.ker (f - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro P ⟨S, hS, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hf S hS))
  have h := hsub hX
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply] at h
  exact sub_eq_zero.mp h

theorem peripheral_echo_eq_suffix {d x : ℕ} (hd : 2 ≤ d)
    (g : Operators (PairLabels d x)) (rot : Operators (PairLabels d x) →ₗ[ℂ] Operators (PairLabels d x))
    (hrot : ∀ X, hsSquared (rot X) = hsSquared X)
    (hfix : ∀ S : Finset (Fin x), IsSuffix S → rot (pairingProduct S) = pairingProduct S)
    (hg : ∀ i j, ‖g i j‖ ≤ 1) (hgood : ∀ i j, EchoPatternEq i j → g i j = 1)
    (hbad : ∀ i j, ¬EchoPatternEq i j → ‖g i j‖ < 1)
    (hcoeff : ∀ (X : Operators (PairLabels d x)) (z : ℂ), EchoSupported X → rot X = z • X →
      ∃ c : Finset (Fin x) → ℂ, X = ∑ T, c T • pairingProduct T)
    (X : Operators (PairLabels d x)) (hX : X ≠ 0) (z : ℂ) :
    (‖z‖ = 1 ∧ dephase g (rot X) = z • X) ↔ (z = 1 ∧ X ∈ suffixSpace d x) := by
  constructor
  · rintro ⟨hz, he⟩
    obtain ⟨hrotate, hsupport⟩ := peripheral_dephasing_eq EchoPatternEq g rot hrot hg hgood hbad X z hz he
    obtain ⟨c, hc⟩ := hcoeff X z hsupport hrotate
    have hterms : ∀ T, c T • pairingProduct (d := d) T ∈ suffixSpace d x := by
      intro T
      by_cases hT : IsSuffix T
      · exact (suffixSpace d x).smul_mem _ (Submodule.subset_span ⟨T, hT, rfl⟩)
      · rw [nonsuffix_coefficients_zero hd c (hc ▸ hsupport) T hT, zero_smul]
        exact (suffixSpace d x).zero_mem
    have hmem : X ∈ suffixSpace d x := by
      rw [hc]
      exact (suffixSpace d x).sum_mem fun T _ => hterms T
    have hscalar : (z - 1) • X = 0 := by
      rw [sub_smul, one_smul, ← hrotate, map_fixes_suffixSpace rot hfix hmem, sub_self]
    exact ⟨sub_eq_zero.mp ((smul_eq_zero.mp hscalar).resolve_right hX), hmem⟩
  · rintro ⟨rfl, hmem⟩
    have hdephase : dephaseLinear g X = X := by
      apply map_fixes_suffixSpace (dephaseLinear g) _ hmem
      exact fun T hT => dephase_pairingProduct g hgood T hT
    change dephase g X = X at hdephase
    rw [map_fixes_suffixSpace rot hfix hmem]
    exact ⟨norm_one, by simpa only [one_smul] using hdephase⟩

end

end PC004582

#print axioms PC004582.peripheral_echo_eq_suffix

/- Reindex the physical row and column labels of the registered pairing vectors. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary
open scoped BigOperators Classical

def leftWire {x : ℕ} (i : Fin x) : Fin (2 * x) := ⟨i.val, by have := i.isLt; omega⟩

def rightWire {x : ℕ} (i : Fin x) : Fin (2 * x) :=
  ⟨2 * x - 1 - i.val, by have := i.isLt; omega⟩

def foldedRow {d x : ℕ} (a : Boundary d x) : PairLabels d x :=
  fun i => ((a (leftWire i)).1, (a (rightWire i)).1)

def foldedColumn {d x : ℕ} (a : Boundary d x) : PairLabels d x :=
  fun i => ((a (leftWire i)).2, (a (rightWire i)).2)

def unfoldBoundary {d x : ℕ} (p q : PairLabels d x) : Boundary d x := fun j =>
  if hj : j.val < x then
    let i : Fin x := ⟨j.val, hj⟩
    ((p i).1, (q i).1)
  else
    let i : Fin x := ⟨2 * x - 1 - j.val, by have := j.isLt; omega⟩
    ((p i).2, (q i).2)

theorem unfoldBoundary_left {d x : ℕ} (p q : PairLabels d x) (i : Fin x) :
    unfoldBoundary p q (leftWire i) = ((p i).1, (q i).1) := by
  simp [unfoldBoundary, leftWire, i.isLt]

theorem unfoldBoundary_right {d x : ℕ} (p q : PairLabels d x) (i : Fin x) :
    unfoldBoundary p q (rightWire i) = ((p i).2, (q i).2) := by
  have hno : ¬(2 * x - 1 - i.val < x) := by have := i.isLt; omega
  have hidx (h : 2 * x - 1 - (2 * x - 1 - i.val) < x) :
      (⟨2 * x - 1 - (2 * x - 1 - i.val), h⟩ : Fin x) = i := by
    apply Fin.ext
    have := i.isLt
    change 2 * x - 1 - (2 * x - 1 - i.val) = i.val
    omega
  simp only [unfoldBoundary, rightWire, dite_eq_right hno, hidx]

def foldedIndexEquiv (d x : ℕ) : Boundary d x ≃ PairLabels d x × PairLabels d x where
  toFun a := (foldedRow a, foldedColumn a)
  invFun p := unfoldBoundary p.1 p.2
  left_inv a := by
    funext j
    change unfoldBoundary (foldedRow a) (foldedColumn a) j = a j
    by_cases hj : j.val < x
    · have he : leftWire (⟨j.val, hj⟩ : Fin x) = j := Fin.ext rfl
      rw [← he, unfoldBoundary_left]
      rfl
    · let i : Fin x := ⟨2 * x - 1 - j.val, by have := j.isLt; omega⟩
      have he : rightWire i = j := by
        apply Fin.ext
        have := j.isLt
        change 2 * x - 1 - (2 * x - 1 - j.val) = j.val
        omega
      rw [← he, unfoldBoundary_right]
      rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [foldedRow, unfoldBoundary_left, unfoldBoundary_right]
    · funext i
      simp [foldedColumn, unfoldBoundary_left, unfoldBoundary_right]

def lastPairs {x : ℕ} (k : Fin (x + 1)) : Finset (Fin x) :=
  Finset.univ.filter (fun i => x - k.val ≤ i.val)

theorem lastPairs_isSuffix {x : ℕ} (k : Fin (x + 1)) : IsSuffix (lastPairs k) := by
  intro i hi j hij
  simp only [lastPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hij.le

theorem suffix_is_lastPairs {x : ℕ} (S : Finset (Fin x)) (hS : IsSuffix S) :
    ∃ k : Fin (x + 1), S = lastPairs k := by
  by_cases h : S.Nonempty
  · let i := S.min' h
    let k : Fin (x + 1) := ⟨x - i.val, by omega⟩
    refine ⟨k, ?_⟩
    have hk : x - k.val = i.val := by
      have := i.isLt
      change x - (x - i.val) = i.val
      omega
    ext j
    simp only [lastPairs, Finset.mem_filter, Finset.mem_univ, true_and, hk]
    change j ∈ S ↔ i ≤ j
    constructor
    · exact fun hj => Finset.min'_le S j hj
    · intro hij
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact hS i (Finset.min'_mem S h) j hlt
      · exact Finset.min'_mem S h
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    refine ⟨0, ?_⟩
    rw [he]
    ext i
    simp [lastPairs, Nat.not_le_of_gt i.isLt]

theorem pairingProduct_lastPairs {d x : ℕ} (k : Fin (x + 1)) (a : Boundary d x) :
    pairingProduct (lastPairs k) (foldedRow a) (foldedColumn a) =
      ((d : ℂ)⁻¹) ^ (lastPairs k).card * pairingVector d x k a := by
  classical
  let c (i : Fin x) : ℂ := if i ∈ lastPairs k then (d : ℂ)⁻¹ else 1
  let f (i : Fin x) : ℂ :=
    if x - k.val ≤ i.val then (if a (leftWire i) = a (rightWire i) then 1 else 0)
    else (if (a (leftWire i)).1 = (a (leftWire i)).2 ∧ (a (rightWire i)).1 = (a (rightWire i)).2 then 1 else 0)
  have hc : ∏ i, c i = ((d : ℂ)⁻¹) ^ (lastPairs k).card := by
    dsimp [c]
    rw [← Finset.prod_filter]
    simp
  rw [← hc]
  change (∏ i, echoFactor (lastPairs k) (foldedRow a) (foldedColumn a) i) = (∏ i, c i) * (∏ i, f i)
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : x - k.val ≤ i.val
  · have ha : ((a (leftWire i)).1 = (a (rightWire i)).1 ∧ (a (leftWire i)).2 = (a (rightWire i)).2) ↔
        a (leftWire i) = a (rightWire i) := Prod.ext_iff.symm
    simp only [echoFactor, foldedRow, foldedColumn, c, f, lastPairs, Finset.mem_filter, Finset.mem_univ,
      true_and, hi, ite_true, ha, mul_ite, mul_one, mul_zero]
  · simp only [echoFactor, foldedRow, foldedColumn, c, f, lastPairs, Finset.mem_filter, Finset.mem_univ,
      true_and, hi, ite_false, Prod.mk.injEq, one_mul]

end

end PC004582

#print axioms PC004582.foldedIndexEquiv
#print axioms PC004582.pairingProduct_lastPairs

/- One-dimensional analytic zero sets and the Fubini step for Haar saturation. -/
namespace PC004582

open MeasureTheory Filter Set
open scoped Pointwise Topology

theorem ae_analytic_real_ne_zero {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) (h : ∃ t, f t ≠ 0) :
    ∀ᵐ t ∂volume, f t ≠ 0 := by
  obtain ⟨t, ht⟩ := h
  rcases hf.eqOn_or_eventually_ne_of_preconnected (g := fun _ => 0) analyticOnNhd_const isPreconnected_univ with hzero | hne
  · exact (ht (hzero (mem_univ t))).elim
  · have hfilter : ae (volume : Measure ℝ) ≤ codiscreteWithin (univ : Set ℝ) := by
      simpa only [Measure.restrict_univ] using
        (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ)
    exact hne.filter_mono hfilter

theorem haar_saturation_ae_eq {G T : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableSpace T] (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (ν : Measure T) [IsProbabilityMeasure ν] (a : T → G) (ha : Measurable a) (S Z : Set G)
    (hS : MeasurableSet S) (hZ : MeasurableSet Z) (hZS : Z ⊆ S)
    (hsection : ∀ x, ∀ᵐ t ∂ν, a t * x ∈ S ↔ x ∈ Z) : Z =ᵐ[μ] S := by
  let P : Set (G × T) := (fun p : G × T => a p.2 * p.1) ⁻¹' S
  let Q : Set (G × T) := Z ×ˢ univ
  have hP : MeasurableSet P := hS.preimage ((ha.comp measurable_snd).mul measurable_fst)
  have hQ : MeasurableSet Q := hZ.prod MeasurableSet.univ
  have hZmeasure : (μ.prod ν) P = μ Z := by
    have hPQ : P =ᵐ[μ.prod ν] Q := by
      have hpoint : ∀ᵐ p ∂μ.prod ν, p ∈ P ↔ p ∈ Q := by
        apply (Measure.ae_prod_iff_ae_ae ((hP.mem.iff hQ.mem).setOf)).mpr
        exact ae_of_all _ fun x => by simpa [P, Q] using hsection x
      exact hpoint.mono fun _ h => propext h
    rw [measure_congr hPQ, Measure.prod_prod, measure_univ, mul_one]
  have hSmeasure : (μ.prod ν) P = μ S := by
    rw [Measure.prod_apply_symm hP]
    have he (t : T) : μ ((fun x : G => (x, t)) ⁻¹' P) = μ S :=
      (measurePreserving_mul_left μ (a t)).measure_preimage hS.nullMeasurableSet
    simp only [he, lintegral_const, measure_univ, mul_one]
  exact ae_eq_of_subset_of_measure_ge hZS (hSmeasure.symm.trans hZmeasure).le hZ.nullMeasurableSet (by finiteness)

theorem haar_analytic_orbit_invariance {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] (μ : Measure G)
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] (f : G → ℝ) (hf : Continuous f)
    (a : ℝ → G) (ha : Continuous a) (ha₀ : a 0 = 1) (ha_add : ∀ s t, a (s + t) = a s * a t)
    (hpath : ∀ x, AnalyticOnNhd ℝ (fun t => f (a t * x)) univ) (s : ℝ) :
    (fun x => a s * x) ⁻¹' {x | f x = 0} =ᵐ[μ] {x | f x = 0} := by
  let S : Set G := {x | f x = 0}
  let Z : Set G := ⋂ q : ℚ, (fun x : G => a (q : ℝ) * x) ⁻¹' S
  have hS : MeasurableSet S := hf.measurable (measurableSet_singleton 0)
  have hZ : MeasurableSet Z := MeasurableSet.iInter fun q =>
    hS.preimage (measurable_const_mul (a (q : ℝ)))
  have hmem (x : G) : x ∈ Z ↔ ∀ t : ℝ, f (a t * x) = 0 := by
    rw [mem_iInter]
    constructor
    · intro hx t
      let T : Set ℝ := {r | f (a r * x) = 0}
      have hT : IsClosed T := isClosed_eq (hf.comp (ha.mul continuous_const)) continuous_const
      have hr : range (fun q : ℚ => (q : ℝ)) ⊆ T := by
        rintro _ ⟨q, rfl⟩
        exact hx q
      have hd := (Rat.denseRange_cast (𝕜 := ℝ)).closure_eq
      have hsub := hT.closure_subset_iff.mpr hr
      exact hsub (by rw [hd]; exact mem_univ t)
    · intro h q
      exact h (q : ℝ)
  have hsub : Z ⊆ S := by
    intro x hx
    have he := (hmem x).mp hx 0
    simpa only [S, Set.mem_ofPred_eq, ha₀, one_mul] using he
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  have hsection (x : G) : ∀ᵐ t ∂ν, a t * x ∈ S ↔ x ∈ Z := by
    by_cases hx : x ∈ Z
    · exact ae_of_all _ fun t => iff_of_true ((hmem x).mp hx t) hx
    · have hn : ∃ t : ℝ, f (a t * x) ≠ 0 := not_forall.mp (fun h => hx ((hmem x).mpr h))
      exact (ae_restrict_of_ae (ae_analytic_real_ne_zero (hpath x) hn)).mono fun t ht => iff_of_false ht hx
  have hZae : Z =ᵐ[μ] S := haar_saturation_ae_eq μ ν a ha.measurable S Z hS hZ hsub hsection
  have hZinv : (fun x => a s * x) ⁻¹' Z = Z := by
    ext x
    rw [mem_preimage, hmem, hmem]
    constructor
    · intro h t
      simpa only [← mul_assoc, ← ha_add, sub_add_cancel] using h (t - s)
    · intro h t
      simpa only [ha_add, mul_assoc] using h (t + s)
  have he := (measurePreserving_mul_left μ (a s)).quasiMeasurePreserving.ae hZae
  change (fun x => a s * x) ⁻¹' Z =ᵐ[μ] (fun x => a s * x) ⁻¹' S at he
  rw [hZinv] at he
  exact he.symm.trans hZae

def AnalyticOrbitSteps {G : Type*} [Group G] [TopologicalSpace G] (f : G → ℝ) : Set G :=
  {g | ∃ a : ℝ → G, Continuous a ∧ a 0 = 1 ∧ (∀ s t, a (s + t) = a s * a t) ∧
    (∀ x, AnalyticOnNhd ℝ (fun t => f (a t * x)) univ) ∧ a 1 = g}

theorem haar_ae_ne_zero_of_analytic_steps {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (f : G → ℝ) (hf : Continuous f) (hn : ∃ x, f x ≠ 0)
    (hgen : Subgroup.closure (AnalyticOrbitSteps f) = ⊤) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  let S : Set G := {x | f x = 0}
  have hS : IsClosed S := isClosed_eq hf continuous_const
  have hstep : AnalyticOrbitSteps f ⊆ MulAction.aestabilizer G μ S := by
    intro g hg
    obtain ⟨a, ha, ha₀, ha_add, hpath, hg⟩ := hg
    have hprod : a (-1) * g = 1 := by
      rw [← hg, ← ha_add, neg_add_cancel, ha₀]
    have hi : a (-1) = g⁻¹ := by
      calc
        _ = a (-1) * g * g⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [hprod, one_mul]
    have h := haar_analytic_orbit_invariance μ f hf a ha ha₀ ha_add hpath (-1)
    rw [hi] at h
    apply MulAction.mem_aestabilizer.mpr
    change (g⁻¹ • ·) ⁻¹' S =ᵐ[μ] S at h
    simpa only [preimage_smul, inv_inv] using h
  have hle : Subgroup.closure (AnalyticOrbitSteps f) ≤ MulAction.aestabilizer G μ S :=
    (Subgroup.closure_le (MulAction.aestabilizer G μ S)).2 hstep
  have htop : MulAction.aestabilizer G μ S = ⊤ := top_unique (hgen ▸ hle)
  have h := MulAction.aeconst_of_aestabilizer_eq_top G hS.measurableSet.nullMeasurableSet htop
  rcases eventuallyEmptyOrUniv_iff.mp h with hfull | hempty
  · obtain ⟨x, hx⟩ := hn
    have he : S = univ := hS.ae_eq_univ_iff_eq.mp (hfull.mono fun _ hx => by simpa using hx)
    have hx' : x ∈ S := by rw [he]; exact mem_univ _
    exact (hx hx').elim
  · exact hempty

end PC004582

#print axioms PC004582.ae_analytic_real_ne_zero
#print axioms PC004582.haar_saturation_ae_eq
#print axioms PC004582.haar_analytic_orbit_invariance
#print axioms PC004582.haar_ae_ne_zero_of_analytic_steps

/- Ordered matrix products and the finite sum over their internal indices. -/
namespace PC004582

open Matrix
open scoped BigOperators Classical

/-- The last matrix encountered acts on the left. -/
def stripProduct {A : Type*} [Monoid A] {n : ℕ} (M : Fin n → A) : A :=
  (List.ofFn M).reverse.prod

@[simp] theorem stripProduct_zero {A : Type*} [Monoid A] (M : Fin 0 → A) : stripProduct M = 1 := by
  simp [stripProduct]

theorem stripProduct_succ {A : Type*} [Monoid A] {n : ℕ} (M : Fin (n + 1) → A) :
    stripProduct M = M (Fin.last n) * stripProduct (fun i : Fin n => M i.castSucc) := by
  simp only [stripProduct, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons]

def stripWeight {I R : Type*} [CommSemiring R] {n : ℕ} (M : Fin n → Matrix I I R)
    (b : Fin (n + 1) → I) : R := ∏ i : Fin n, M i (b i.succ) (b i.castSucc)

private theorem stripWeight_snoc {I R : Type*} [CommSemiring R] {n : ℕ}
    (M : Fin (n + 1) → Matrix I I R) (b : Fin (n + 1) → I) (v : I) :
    stripWeight M (Fin.snoc b v) =
      stripWeight (fun i : Fin n => M i.castSucc) b * M (Fin.last n) v (b (Fin.last n)) := by
  rw [stripWeight, Fin.prod_univ_castSucc]
  simp only [stripWeight, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← Fin.castSucc_succ, Fin.snoc_castSucc]

theorem stripProduct_apply {I R : Type*} [Fintype I] [DecidableEq I] [CommSemiring R] {n : ℕ}
    (M : Fin n → Matrix I I R) (u v : I) :
    stripProduct M u v = ∑ b : Fin (n + 1) → I,
      if b 0 = v ∧ b (Fin.last n) = u then stripWeight M b else 0 := by
  classical
  induction n generalizing u v with
  | zero =>
    rw [stripProduct_zero, Matrix.one_apply]
    symm
    calc
      _ = ∑ a : I, if a = v ∧ a = u then (1 : R) else 0 := by
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) I) _ _ ?_
        intro b
        simp [stripWeight, Equiv.funUnique, Fin.last_zero]
      _ = _ := by
        have he (a : I) : (if a = v ∧ a = u then (1 : R) else 0) =
            if a = v then (if u = v then 1 else 0) else 0 := by
          by_cases ha : a = v
          · subst a
            simp [eq_comm]
          · simp [ha]
        simp_rw [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | succ n ih =>
    let A := M (Fin.last n)
    let B (i : Fin n) := M i.castSucc
    have he₁ : (∑ b : Fin (n + 2) → I,
        if b 0 = v ∧ b (Fin.last (n + 1)) = u then stripWeight M b else 0) =
        ∑ t : I, ∑ b : Fin (n + 1) → I,
          if b 0 = v ∧ t = u then stripWeight B b * A t (b (Fin.last n)) else 0 := by
      calc
        _ = ∑ p : I × (Fin (n + 1) → I),
            if p.2 0 = v ∧ p.1 = u then stripWeight B p.2 * A p.1 (p.2 (Fin.last n)) else 0 := by
          refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 2) => I)).symm _ _ ?_
          intro b
          change _ = if Fin.init b 0 = v ∧ b (Fin.last (n + 1)) = u then
            stripWeight B (Fin.init b) * A (b (Fin.last (n + 1))) (Fin.init b (Fin.last n)) else 0
          have hb := stripWeight_snoc M (Fin.init b) (b (Fin.last (n + 1)))
          rw [Fin.snoc_init_self] at hb
          rw [hb]
          rfl
        _ = _ := Fintype.sum_prod_type _
    rw [he₁, Finset.sum_eq_single u]
    · rw [stripProduct_succ, Matrix.mul_apply]
      simp_rw [ih, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b 0 = v
      · simp only [hb, true_and, and_true, ite_true, A]
        rw [Finset.sum_eq_single (b (Fin.last n))]
        · simp [mul_comm, B]
        · intro a _ ha
          simp [Ne.symm ha]
        · simp
      · simp [hb]
    · intro a _ ha
      simp [ha]
    · simp

end PC004582

#print axioms PC004582.stripProduct_apply

/- The registered folded strip is a normalized memory contraction of two ordinary strips. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped BigOperators ComplexConjugate Matrix Kronecker Classical

theorem stripProduct_endpoints {I R : Type*} [Fintype I] [DecidableEq I] [CommSemiring R] {n : ℕ}
    (M : Fin n → Matrix I I R) (f g : I → R) :
    (∑ u : I, ∑ v : I, f u * g v * stripProduct M u v) =
      ∑ b : Fin (n + 1) → I, f (b (Fin.last n)) * g (b 0) * stripWeight M b := by
  classical
  let h (u v : I) (b : Fin (n + 1) → I) :=
    f u * g v * (if b 0 = v ∧ b (Fin.last n) = u then stripWeight M b else 0)
  calc
    _ = ∑ u : I, ∑ v : I, ∑ b : Fin (n + 1) → I, h u v b := by
      simp only [stripProduct_apply, Finset.mul_sum, h]
    _ = ∑ u : I, ∑ b : Fin (n + 1) → I, ∑ v : I, h u v b := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑ b : Fin (n + 1) → I, ∑ u : I, ∑ v : I, h u v b := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_eq_single (b (Fin.last n))]
      · rw [Finset.sum_eq_single (b 0)]
        · simp [h]
        · intro v _ hv
          simp [h, Ne.symm hv]
        · simp
      · intro u _ hu
        simp [h, Ne.symm hu]
      · simp

private theorem stripProduct_kronecker {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {n : ℕ} (A : Fin n → Matrix I I ℂ) (B : Fin n → Matrix J J ℂ) :
    stripProduct (fun i => A i ⊗ₖ B i) = stripProduct A ⊗ₖ stripProduct B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stripProduct_succ, stripProduct_succ A, stripProduct_succ B, ih, ← mul_kronecker_mul]

private theorem stripProduct_conj {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (A : Fin n → Matrix I I ℂ) : stripProduct (fun i => (A i).map conj) = (stripProduct A).map conj := by
  change stripProduct (fun i => (starRingEnd ℂ).mapMatrix (A i)) = (starRingEnd ℂ).mapMatrix (stripProduct A)
  simp only [stripProduct, map_list_prod, List.map_reverse, List.map_ofFn, Function.comp_def]

abbrev PhysicalBoundary (d x : ℕ) := Fin (2 * x) → Fin d

/-- A row vertex with fixed physical output and input acts on the memory index. -/
def rowMemorySlice {d x : ℕ} (U : Gate d) (north south : PhysicalBoundary d x) (i : Fin (2 * x)) :
    Matrix (Fin d) (Fin d) ℂ := fun e w =>
  if i.val < x then leftRowVertex U (e, north i) (w, south i)
  else rightRowVertex U (e, north i) (w, south i)

def rowAmplitude {d x : ℕ} (U : Gate d) (north south : PhysicalBoundary d x) : Matrix (Fin d) (Fin d) ℂ :=
  stripProduct (rowMemorySlice U north south)

private def foldedRowSlice {d x : ℕ} (U : Gate d) (north south : Boundary d x) (i : Fin (2 * x)) :
    Matrix (Wire d) (Wire d) ℂ := fun e w =>
  if i.val < x then conj (foldedGate U e (north i) (south i) w) else foldedGate U w (north i) (south i) e

private theorem foldedRowSlice_eq {d x : ℕ} (U : Gate d) (north south : Boundary d x) (i : Fin (2 * x)) :
    foldedRowSlice U north south i =
      rowMemorySlice U (fun j => (north j).1) (fun j => (south j).1) i ⊗ₖ
        (rowMemorySlice U (fun j => (north j).2) (fun j => (south j).2) i).map conj := by
  ext ⟨e₁, e₂⟩ ⟨w₁, w₂⟩
  by_cases hi : i.val < x <;>
    simp [foldedRowSlice, rowMemorySlice, foldedGate, leftRowVertex, rightRowVertex, hi]

private theorem sum_identityState {d : ℕ} (f : Wire d → ℂ) :
    (∑ a : Wire d, identityState a * f a) = ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * ∑ a : Fin d, f (a, a) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · simp [identityState]
  · intro b _ hb
    simp [identityState, Ne.symm hb]
  · simp

theorem row_transfer_eq_amplitudes {d x : ℕ} (U : Gate d) (north south : Boundary d x) :
    transferMatrix .row U north south = (d : ℂ)⁻¹ * ∑ u : Fin d, ∑ v : Fin d,
      rowAmplitude U (fun j => (north j).1) (fun j => (south j).1) u v *
        conj (rowAmplitude U (fun j => (north j).2) (fun j => (south j).2) u v) := by
  let X := rowAmplitude U (fun j => (north j).1) (fun j => (south j).1)
  let Y := rowAmplitude U (fun j => (north j).2) (fun j => (south j).2)
  let Z := stripProduct (foldedRowSlice U north south)
  have hs : Z = X ⊗ₖ Y.map conj := by
    unfold Z X Y rowAmplitude
    rw [show foldedRowSlice U north south = fun i =>
      rowMemorySlice U (fun j => (north j).1) (fun j => (south j).1) i ⊗ₖ
        (rowMemorySlice U (fun j => (north j).2) (fun j => (south j).2) i).map conj from
      funext fun i => foldedRowSlice_eq U north south i, stripProduct_kronecker, stripProduct_conj]
  have hrow : transferMatrix .row U north south =
      ∑ u : Wire d, ∑ v : Wire d, identityState u * identityState v * Z u v := by
    symm
    rw [show Z = stripProduct (foldedRowSlice U north south) from rfl, stripProduct_endpoints]
    unfold transferMatrix
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_comm (identityState (b (Fin.last (2 * x)))) (identityState (b 0))]
    rfl
  rw [hrow, hs]
  simp only [mul_assoc, ← Finset.mul_sum, sum_identityState]
  have hsq : ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rfl
  change ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * (((Real.sqrt (d : ℝ) : ℂ)⁻¹) *
    ∑ u : Fin d, ∑ v : Fin d, X u v * conj (Y u v)) = _
  rw [← mul_assoc, hsq]

end

end PC004582

#print axioms PC004582.row_transfer_eq_amplitudes

/- Multilinearity of the strip over independently chosen physical labels. -/
namespace PC004582

noncomputable section

open Matrix
open scoped BigOperators Matrix Classical

theorem stripProduct_append {A : Type*} [Monoid A] {n m : ℕ} (A₁ : Fin n → A) (A₂ : Fin m → A) :
    stripProduct (Fin.append A₁ A₂) = stripProduct A₂ * stripProduct A₁ := by
  simp [stripProduct, List.reverse_append, List.prod_append]

theorem stripProduct_sum_smul {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    {n : ℕ} (A : Fin n → S → Matrix I I ℂ) (c : Fin n → S → ℂ) :
    stripProduct (fun i => ∑ a : S, c i a • A i a) =
      ∑ p : Fin n → S, (∏ i, c i (p i)) • stripProduct (fun i => A i (p i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stripProduct_succ, ih (fun i => A i.castSucc) (fun i => c i.castSucc)]
    simp only [Finset.sum_mul, Finset.mul_sum]
    symm
    calc
      _ = ∑ p : S × (Fin n → S),
          (c (Fin.last n) p.1 • A (Fin.last n) p.1) *
            ((∏ i : Fin n, c i.castSucc (p.2 i)) • stripProduct (fun i : Fin n => A i.castSucc (p.2 i))) := by
        refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => S)).symm _ _ ?_
        intro p
        change (∏ i, c i (p i)) • stripProduct (fun i => A i (p i)) =
          (c (Fin.last n) (p (Fin.last n)) • A (Fin.last n) (p (Fin.last n))) *
            ((∏ i : Fin n, c i.castSucc (p i.castSucc)) • stripProduct (fun i : Fin n => A i.castSucc (p i.castSucc)))
        rw [Fin.prod_univ_castSucc, stripProduct_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [mul_comm (c (Fin.last n) (p (Fin.last n)))]
      _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_comm]

end

end PC004582

#print axioms PC004582.stripProduct_sum_smul

/- Controlled memory branches of the exact row-strip amplitudes. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped BigOperators ComplexConjugate Matrix Classical

def memoryVertex {d : ℕ} (p : GateParameters d) (a : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  p.1.2.1.valᵀ * Matrix.diagonal (fun k => twoSitePhase p.2 (k, a)) * p.1.1.2.valᵀ

private theorem memoryVertex_apply {d : ℕ} (p : GateParameters d) (a e w : Fin d) :
    memoryVertex p a e w = ∑ k : Fin d, p.1.2.1.val k e * twoSitePhase p.2 (k, a) * p.1.1.2.val w k := by
  rw [memoryVertex, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

private theorem leftRowVertex_entry {d : ℕ} (p : GateParameters d) (e n w s : Fin d) :
    leftRowVertex (familyGate p) (e, n) (w, s) = ∑ a : Fin d,
      (p.1.2.2.val a n * p.1.1.1.val s a) * memoryVertex p a e w := by
  rw [leftRowVertex, familyGate_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [memoryVertex_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k _
  change p.1.1.1.val s a * p.1.1.2.val w k * twoSitePhase p.2 (k, a) *
      (p.1.2.1.val k e * p.1.2.2.val a n) = _
  ring

private theorem rightRowVertex_entry {d : ℕ} (p : GateParameters d) (e n w s : Fin d) :
    rightRowVertex (familyGate p) (e, n) (w, s) = ∑ a : Fin d,
      (conj (p.1.2.2.val a n) * conj (p.1.1.1.val s a)) * (memoryVertex p a)ᴴ e w := by
  rw [rightRowVertex, familyGate_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply, Complex.star_def, memoryVertex_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_mul]
  ring

def preVertex {d x : ℕ} (p : GateParameters d) (j : Fin (2 * x)) : Matrix (Fin d) (Fin d) ℂ :=
  if j.val < x then p.1.1.1.valᵀ else p.1.1.1.valᴴ

def postVertex {d x : ℕ} (p : GateParameters d) (j : Fin (2 * x)) : Matrix (Fin d) (Fin d) ℂ :=
  if j.val < x then p.1.2.2.valᵀ else p.1.2.2.valᴴ

def branchVertex {d x : ℕ} (p : GateParameters d) (j : Fin (2 * x)) (a : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  if j.val < x then memoryVertex p a else (memoryVertex p a)ᴴ

def branchMatrix {d x : ℕ} (p : GateParameters d) (a : PhysicalBoundary d x) : Matrix (Fin d) (Fin d) ℂ :=
  stripProduct (fun j => branchVertex p j (a j))

def physicalPre {d x : ℕ} (p : GateParameters d) : Operators (PhysicalBoundary d x) :=
  fun a b => ∏ j : Fin (2 * x), preVertex p j (a j) (b j)

def physicalPost {d x : ℕ} (p : GateParameters d) : Operators (PhysicalBoundary d x) :=
  fun a b => ∏ j : Fin (2 * x), postVertex p j (a j) (b j)

private theorem rowMemorySlice_eq_branches {d x : ℕ} (p : GateParameters d) (north south : PhysicalBoundary d x)
    (j : Fin (2 * x)) : rowMemorySlice (familyGate p) north south j =
      ∑ a : Fin d, (postVertex p j (north j) a * preVertex p j a (south j)) • branchVertex p j a := by
  ext e w
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hj : j.val < x
  · simpa only [rowMemorySlice, preVertex, postVertex, branchVertex, hj, ite_true, Matrix.transpose_apply] using
      leftRowVertex_entry p e (north j) w (south j)
  · simpa only [rowMemorySlice, preVertex, postVertex, branchVertex, hj, ite_false, Matrix.conjTranspose_apply,
      Complex.star_def] using rightRowVertex_entry p e (north j) w (south j)

theorem rowAmplitude_eq_branches {d x : ℕ} (p : GateParameters d) (north south : PhysicalBoundary d x) :
    rowAmplitude (familyGate p) north south = ∑ a : PhysicalBoundary d x,
      (physicalPost p north a * physicalPre p a south) • branchMatrix p a := by
  unfold rowAmplitude
  rw [show rowMemorySlice (familyGate p) north south = fun j =>
    ∑ a : Fin d, (postVertex p j (north j) a * preVertex p j a (south j)) • branchVertex p j a from
    funext (rowMemorySlice_eq_branches p north south), stripProduct_sum_smul]
  simp only [Finset.prod_mul_distrib, physicalPost, physicalPre, branchMatrix]

private theorem memoryVertex_unitary {d : ℕ} (p : GateParameters d) (a : Fin d) :
    memoryVertex p a ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  unfold memoryVertex
  apply mul_mem
  · apply mul_mem (Matrix.transpose_mem_unitaryGroup_iff.mpr p.1.2.1.property)
    apply Matrix.diagonal_mem_unitary.mpr
    rw [Unitary.mem_iff]
    have hunit (k : Fin d) : twoSitePhase p.2 (k, a) * conj (twoSitePhase p.2 (k, a)) = 1 := by
      have hn : ‖twoSitePhase p.2 (k, a)‖ = 1 := Complex.norm_exp_I_mul_ofReal _
      rw [Complex.mul_conj', hn]
      norm_num
    exact ⟨funext fun k => (mul_comm _ _).trans (hunit k), funext hunit⟩
  · exact Matrix.transpose_mem_unitaryGroup_iff.mpr p.1.1.2.property

private theorem branchVertex_unitary {d x : ℕ} (p : GateParameters d) (j : Fin (2 * x)) (a : Fin d) :
    branchVertex p j a ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  unfold branchVertex
  split_ifs
  · exact memoryVertex_unitary p a
  · exact Unitary.star_mem (memoryVertex_unitary p a)

private theorem stripProduct_mem {A : Type*} [Monoid A] {n : ℕ} (S : Submonoid A)
    (M : Fin n → A) (hM : ∀ i, M i ∈ S) : stripProduct M ∈ S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stripProduct_succ]
    exact mul_mem (hM _) (ih _ (fun i => hM i.castSucc))

def branchUnitary {d x : ℕ} (p : GateParameters d) (a : PhysicalBoundary d x) : LocalUnitary d :=
  ⟨branchMatrix p a, stripProduct_mem _ _ (fun j => branchVertex_unitary p j (a j))⟩

end

end PC004582

#print axioms PC004582.rowAmplitude_eq_branches
#print axioms PC004582.branchUnitary

/- The exact row kernel in terms of the two physical rotations and the memory overlap. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped BigOperators ComplexConjugate Matrix Classical

def physicalWire {d x : ℕ} (a b : PhysicalBoundary d x) : Boundary d x := fun j => (a j, b j)

def physicalOverlap {d x : ℕ} (p : GateParameters d) : Operators (PhysicalBoundary d x) :=
  fun a b => memoryOverlap (branchUnitary p a) (branchUnitary p b)

private theorem overlap_eq_entry_sum {d : ℕ} (M N : LocalUnitary d) :
    memoryOverlap M N = (d : ℂ)⁻¹ * ∑ u : Fin d, ∑ v : Fin d, M.val u v * conj (N.val u v) := by
  unfold memoryOverlap
  rw [div_eq_inv_mul]
  congr 1
  rw [Matrix.trace, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  change (N.valᴴ * M.val) v v = _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro u _
  exact mul_comm _ _

private theorem sum_product_expansion {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (A : I → K → ℂ) (B : J → K → ℂ) :
    (∑ k : K, (∑ i : I, A i k) * (∑ j : J, B j k)) =
      ∑ i : I, ∑ j : J, ∑ k : K, A i k * B j k := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  exact Finset.sum_comm

theorem row_transfer_eq_overlap {d x : ℕ} (p : GateParameters d) (n₁ n₂ s₁ s₂ : PhysicalBoundary d x) :
    transferMatrix .row (familyGate p) (physicalWire n₁ n₂) (physicalWire s₁ s₂) =
      ∑ a : PhysicalBoundary d x, ∑ b : PhysicalBoundary d x,
        (physicalPost p n₁ a * conj (physicalPost p n₂ b)) * physicalOverlap p a b *
          (physicalPre p a s₁ * conj (physicalPre p b s₂)) := by
  let c₁ (a : PhysicalBoundary d x) := physicalPost p n₁ a * physicalPre p a s₁
  let c₂ (b : PhysicalBoundary d x) := physicalPost p n₂ b * physicalPre p b s₂
  rw [row_transfer_eq_amplitudes]
  change (d : ℂ)⁻¹ * ∑ u : Fin d, ∑ v : Fin d,
      rowAmplitude (familyGate p) n₁ s₁ u v * conj (rowAmplitude (familyGate p) n₂ s₂ u v) = _
  simp only [rowAmplitude_eq_branches, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum]
  let f (k : Fin d × Fin d) :=
      (∑ a : PhysicalBoundary d x, c₁ a * branchMatrix p a k.1 k.2) *
        (∑ b : PhysicalBoundary d x, conj (c₂ b * branchMatrix p b k.1 k.2))
  change (d : ℂ)⁻¹ * (∑ u : Fin d, ∑ v : Fin d, f (u, v)) = _
  rw [← Fintype.sum_prod_type f]
  change (d : ℂ)⁻¹ * ∑ k : Fin d × Fin d,
      (∑ a : PhysicalBoundary d x, c₁ a * branchMatrix p a k.1 k.2) *
        (∑ b : PhysicalBoundary d x, conj (c₂ b * branchMatrix p b k.1 k.2)) = _
  simp only [map_mul]
  rw [sum_product_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have he : (∑ k : Fin d × Fin d, (c₁ a * branchMatrix p a k.1 k.2) *
        (conj (c₂ b) * conj (branchMatrix p b k.1 k.2))) =
      (c₁ a * conj (c₂ b)) * ∑ k : Fin d × Fin d, branchMatrix p a k.1 k.2 * conj (branchMatrix p b k.1 k.2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he, physicalOverlap, overlap_eq_entry_sum, Fintype.sum_prod_type]
  simp only [c₁, c₂, map_mul, branchUnitary]
  ring

end

end PC004582

#print axioms PC004582.row_transfer_eq_overlap

/- The right half of the row strip reverses and adjoints the left memory word. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped Matrix Classical

private theorem stripProduct_first {A : Type*} [Monoid A] {n : ℕ} (M : Fin (n + 1) → A) :
    stripProduct M = stripProduct (fun i : Fin n => M i.succ) * M 0 := by
  simp [stripProduct, List.ofFn_succ, List.reverse_cons]

private theorem stripProduct_rev_adjoint {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (A : Fin n → Matrix I I ℂ) :
    stripProduct (fun i => (A i.rev)ᴴ) = (stripProduct A)ᴴ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stripProduct_succ, stripProduct_first A, Matrix.conjTranspose_mul]
    simp only [Fin.rev_last, Fin.rev_castSucc]
    rw [ih (fun i => A i.succ)]

private theorem stripProduct_cast {A : Type*} [Monoid A] {n m : ℕ} (h : n = m) (M : Fin n → A) :
    stripProduct (fun i : Fin m => M (Fin.cast h.symm i)) = stripProduct M := by
  subst m
  rfl

def memoryPath {d x : ℕ} (p : GateParameters d) (a : Fin x → Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  stripProduct (fun i => memoryVertex p (a i))

theorem branchMatrix_eq_echo {d x : ℕ} (p : GateParameters d) (a : PhysicalBoundary d x) :
    branchMatrix p a = (memoryPath p fun i => a (rightWire i))ᴴ * memoryPath p (fun i => a (leftWire i)) := by
  let L (i : Fin x) := memoryVertex p (a (leftWire i))
  let R (i : Fin x) := memoryVertex p (a (rightWire i))
  have h := two_mul x
  have happend : (fun i : Fin (x + x) => branchVertex p (Fin.cast h.symm i) (a (Fin.cast h.symm i))) =
      Fin.append L (fun i => (R i.rev)ᴴ) := by
    funext j
    induction j using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      have he : Fin.cast h.symm (Fin.castAdd x i) = leftWire i := Fin.ext rfl
      rw [he]
      simp [branchVertex, L, leftWire, i.isLt]
    | right i =>
      rw [Fin.append_right]
      have he : Fin.cast h.symm (Fin.natAdd x i) = rightWire i.rev := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_natAdd, rightWire, Fin.val_rev]
        have := i.isLt
        omega
      rw [he]
      have hn : ¬(rightWire i.rev).val < x := by
        simp only [rightWire, Fin.val_rev]
        have := i.isLt
        omega
      simp only [branchVertex, hn, ite_false, R]
  unfold branchMatrix
  rw [← stripProduct_cast h, happend, stripProduct_append, stripProduct_rev_adjoint]
  rfl

end

end PC004582

#print axioms PC004582.branchMatrix_eq_echo

/- Tensor-product rotations and preservation of the pairing projectors. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped BigOperators ComplexConjugate Matrix Kronecker Classical

/-- The tensor product whose factors are indexed by sites. -/
def productMatrix {I S : Type*} [Fintype I] (A : I → Operators S) : Operators (I → S) :=
  fun a b => ∏ i, A i (a i) (b i)

theorem productMatrix_mul {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I] (A B : I → Operators S) :
    productMatrix A * productMatrix B = productMatrix (fun i => A i * B i) := by
  classical
  ext a b
  rw [Matrix.mul_apply]
  change (∑ c : I → S, (∏ i, A i (a i) (c i)) * (∏ i, B i (c i) (b i))) =
    ∏ i, ∑ c : S, A i (a i) c * B i c (b i)
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.prod_mul_distrib]

theorem productMatrix_one {I S : Type*} [Fintype I] [DecidableEq S] :
    productMatrix (fun _ : I => (1 : Operators S)) = 1 := by
  classical
  ext a b
  by_cases h : a = b
  · subst b
    simp [productMatrix]
  · have hh : ∃ i, a i ≠ b i := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i, hi⟩ := hh
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem productMatrix_adjoint {I S : Type*} [Fintype I] (A : I → Operators S) :
    (productMatrix A)ᴴ = productMatrix (fun i => (A i)ᴴ) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, productMatrix, map_prod, Complex.star_def]

theorem productMatrix_unitary {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S]
    (A : I → Operators S) (hA : ∀ i, A i ∈ Matrix.unitaryGroup S ℂ) :
    productMatrix A ∈ Matrix.unitaryGroup (I → S) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change productMatrix A * (productMatrix A)ᴴ = 1
  rw [productMatrix_adjoint, productMatrix_mul A (fun i => (A i)ᴴ)]
  have hunit (i : I) : A i * (A i)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hA i)
  simp only [hunit, productMatrix_one]

private def pairKet (d : ℕ) : Wire d → ℂ := fun a => if a.1 = a.2 then 1 else 0

private def pairProjector (d : ℕ) : Operators (Wire d) :=
  (d : ℂ)⁻¹ • Matrix.vecMulVec (pairKet d) (pairKet d)

def pairRotation {d : ℕ} (U : LocalUnitary d) : Operators (Wire d) := U.val ⊗ₖ U.val.map conj

private theorem pairRotation_mul {d : ℕ} (U V : LocalUnitary d) :
    pairRotation (U * V) = pairRotation U * pairRotation V := by
  change (U.val * V.val) ⊗ₖ ((U.val * V.val).map conj) =
    (U.val ⊗ₖ U.val.map conj) * (V.val ⊗ₖ V.val.map conj)
  rw [← mul_kronecker_mul]
  congr 1
  exact map_mul (starRingEnd ℂ).mapMatrix _ _

theorem pairRotation_mulVec_pairKet {d : ℕ} (U : LocalUnitary d) :
    (pairRotation U).mulVec (pairKet d) = pairKet d := by
  funext a
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  change (∑ i : Fin d, ∑ j : Fin d, (U.val a.1 i * conj (U.val a.2 j)) * if i = j then 1 else 0) = _
  simp only [mul_ite, mul_one, mul_zero]
  have hv (i : Fin d) : (∑ j : Fin d, if i = j then U.val a.1 i * conj (U.val a.2 j) else 0) =
      U.val a.1 i * conj (U.val a.2 i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp_rw [hv]
  have hunit : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have h := congrFun (congrFun hunit a.1) a.2
  change (U.val * U.valᴴ) a.1 a.2 = _ at h
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply, pairKet] using h

private theorem pairRotation_fixes_projector {d : ℕ} (U : LocalUnitary d) :
    pairRotation U * pairProjector d * (pairRotation U)ᴴ = pairProjector d := by
  have hs : star (pairKet d) = pairKet d := by
    funext a
    change star (pairKet d a) = pairKet d a
    by_cases ha : a.1 = a.2 <;> simp [pairKet, ha]
  have hv : pairKet d ᵥ* (pairRotation U)ᴴ = pairKet d := by
    rw [Matrix.vecMul_conjTranspose, hs, pairRotation_mulVec_pairKet, hs]
  unfold pairProjector
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    pairRotation_mulVec_pairKet, hv]

def pairedRotation {d x : ℕ} (U : LocalUnitary d) : Operators (PairLabels d x) :=
  productMatrix (fun _ : Fin x => pairRotation U)

theorem pairedRotation_mul {d x : ℕ} (U V : LocalUnitary d) :
    pairedRotation (x := x) (U * V) = pairedRotation U * pairedRotation V := by
  unfold pairedRotation
  rw [productMatrix_mul (fun _ : Fin x => pairRotation U) (fun _ : Fin x => pairRotation V)]
  simp only [pairRotation_mul]

theorem pairRotation_unitary {d : ℕ} (U : LocalUnitary d) :
    pairRotation U ∈ Matrix.unitaryGroup (Wire d) ℂ := by
  apply Matrix.kronecker_mem_unitary U.property
  change U.val.map star ∈ Matrix.unitaryGroup (Fin d) ℂ
  exact Matrix.map_star_mem_unitaryGroup_iff.mpr U.property

theorem pairedRotation_unitary {d x : ℕ} (U : LocalUnitary d) :
    pairedRotation (x := x) U ∈ Matrix.unitaryGroup (PairLabels d x) ℂ :=
  productMatrix_unitary _ (fun _ => pairRotation_unitary U)

theorem pairedRotation_fixes_pairingProduct {d x : ℕ} (U : LocalUnitary d) (S : Finset (Fin x)) :
    pairedRotation U * pairingProduct S * (pairedRotation U)ᴴ = pairingProduct S := by
  let A (i : Fin x) : Operators (Wire d) := if i ∈ S then pairProjector d else 1
  have hp : pairingProduct S = productMatrix A := by
    ext a b
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp only [echoFactor, hi, ite_true, A, pairProjector, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, pairKet]
      split_ifs <;> simp_all
    · simp [echoFactor, A, hi, Matrix.one_apply]
  rw [hp, pairedRotation, productMatrix_adjoint, productMatrix_mul (fun _ : Fin x => pairRotation U) A,
    productMatrix_mul (fun i : Fin x => pairRotation U * A i) (fun _ : Fin x => (pairRotation U)ᴴ)]
  congr 1
  funext i
  by_cases hi : i ∈ S
  · simp [A, hi, pairRotation_fixes_projector]
  · have h : pairRotation U * (pairRotation U)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (pairRotation_unitary U)
    simpa only [A, hi, ite_false, Matrix.mul_one] using h

end

end PC004582

#print axioms PC004582.productMatrix_unitary
#print axioms PC004582.pairedRotation_fixes_pairingProduct

/- The physical site order and the order by mirror pairs. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped BigOperators ComplexConjugate Matrix Kronecker Classical

def mirrorWireEquiv (x : ℕ) : Fin x ⊕ Fin x ≃ Fin (2 * x) where
  toFun := Sum.elim leftWire rightWire
  invFun j := if h : j.val < x then Sum.inl ⟨j.val, h⟩ else
    Sum.inr ⟨2 * x - 1 - j.val, by have := j.isLt; omega⟩
  left_inv i := by
    rcases i with i | i
    · simp [leftWire, i.isLt]
    · have hn : ¬(2 * x - 1 - i.val < x) := by have := i.isLt; omega
      change (if h : 2 * x - 1 - i.val < x then Sum.inl (⟨2 * x - 1 - i.val, h⟩ : Fin x) else
        Sum.inr (⟨2 * x - 1 - (2 * x - 1 - i.val), by have := i.isLt; omega⟩ : Fin x)) = Sum.inr i
      rw [dite_eq_right hn, Sum.inr.injEq]
      apply Fin.ext
      have := i.isLt
      change 2 * x - 1 - (2 * x - 1 - i.val) = i.val
      omega
  right_inv j := by
    change Sum.elim leftWire rightWire (if h : j.val < x then Sum.inl (⟨j.val, h⟩ : Fin x) else
      Sum.inr (⟨2 * x - 1 - j.val, by have := j.isLt; omega⟩ : Fin x)) = j
    split_ifs with h
    · exact Fin.ext rfl
    · apply Fin.ext
      have := j.isLt
      change 2 * x - 1 - (2 * x - 1 - j.val) = j.val
      omega

theorem prod_mirror_wires {R : Type*} [CommMonoid R] {x : ℕ} (f : Fin (2 * x) → R) :
    (∏ j, f j) = ∏ i : Fin x, f (leftWire i) * f (rightWire i) := by
  classical
  calc
    _ = ∏ j : Fin x ⊕ Fin x, f (mirrorWireEquiv x j) :=
      Fintype.prod_equiv (mirrorWireEquiv x).symm _ _ (fun _ => by simp)
    _ = (∏ i : Fin x, f (leftWire i)) * (∏ i : Fin x, f (rightWire i)) := by
      rw [Fintype.prod_sum_type]
      rfl
    _ = _ := (Finset.prod_mul_distrib).symm

def physicalPairsEquiv (d x : ℕ) : PhysicalBoundary d x ≃ PairLabels d x where
  toFun a i := (a (leftWire i), a (rightWire i))
  invFun p j := (mirrorWireEquiv x).symm j |> Sum.elim (fun i => (p i).1) (fun i => (p i).2)
  left_inv a := by
    funext j
    change Sum.elim (fun i => a (leftWire i)) (fun i => a (rightWire i)) ((mirrorWireEquiv x).symm j) = a j
    generalize he : (mirrorWireEquiv x).symm j = t
    have ht : mirrorWireEquiv x t = j := by rw [← he, Equiv.apply_symm_apply]
    cases t <;> exact congrArg a ht
  right_inv p := by
    funext i
    change (Sum.elim (fun i => (p i).1) (fun i => (p i).2) ((mirrorWireEquiv x).symm (leftWire i)),
      Sum.elim (fun i => (p i).1) (fun i => (p i).2) ((mirrorWireEquiv x).symm (rightWire i))) = p i
    rw [show leftWire i = mirrorWireEquiv x (Sum.inl i) from rfl,
      show rightWire i = mirrorWireEquiv x (Sum.inr i) from rfl, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl

def pairPre {d x : ℕ} (p : GateParameters d) : Operators (PairLabels d x) :=
  pairedRotation ⟨p.1.1.1.valᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr p.1.1.1.property⟩

def pairPost {d x : ℕ} (p : GateParameters d) : Operators (PairLabels d x) :=
  pairedRotation ⟨p.1.2.2.valᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr p.1.2.2.property⟩

theorem physicalPre_eq_pairPre {d x : ℕ} (p : GateParameters d) (a b : PhysicalBoundary d x) :
    physicalPre p a b = pairPre p (physicalPairsEquiv d x a) (physicalPairsEquiv d x b) := by
  unfold physicalPre
  rw [prod_mirror_wires]
  apply Finset.prod_congr rfl
  intro i _
  have hn : ¬(rightWire i).val < x := by simp only [rightWire]; have := i.isLt; omega
  have hl : (leftWire i).val < x := i.isLt
  simp only [preVertex, hl, hn, ite_true, ite_false]
  rfl

theorem physicalPost_eq_pairPost {d x : ℕ} (p : GateParameters d) (a b : PhysicalBoundary d x) :
    physicalPost p a b = pairPost p (physicalPairsEquiv d x a) (physicalPairsEquiv d x b) := by
  unfold physicalPost
  rw [prod_mirror_wires]
  apply Finset.prod_congr rfl
  intro i _
  have hn : ¬(rightWire i).val < x := by simp only [rightWire]; have := i.isLt; omega
  have hl : (leftWire i).val < x := i.isLt
  simp only [postVertex, hl, hn, ite_true, ite_false]
  rfl

theorem physicalWire_eq_unfoldBoundary {d x : ℕ} (a b : PhysicalBoundary d x) :
    physicalWire a b = unfoldBoundary (physicalPairsEquiv d x a) (physicalPairsEquiv d x b) := by
  apply (foldedIndexEquiv d x).injective
  rw [show unfoldBoundary (physicalPairsEquiv d x a) (physicalPairsEquiv d x b) =
      (foldedIndexEquiv d x).symm (physicalPairsEquiv d x a, physicalPairsEquiv d x b) from rfl,
    Equiv.apply_symm_apply]
  rfl

def pairOverlap {d x : ℕ} (p : GateParameters d) : Operators (PairLabels d x) :=
  fun a b => physicalOverlap p ((physicalPairsEquiv d x).symm a) ((physicalPairsEquiv d x).symm b)

theorem row_transfer_pairs {d x : ℕ} (p : GateParameters d) (n₁ n₂ s₁ s₂ : PairLabels d x) :
    transferMatrix .row (familyGate p) (unfoldBoundary n₁ n₂) (unfoldBoundary s₁ s₂) =
      ∑ a : PairLabels d x, ∑ b : PairLabels d x,
        (pairPost p n₁ a * conj (pairPost p n₂ b)) * pairOverlap p a b *
          (pairPre p a s₁ * conj (pairPre p b s₂)) := by
  let e := physicalPairsEquiv d x
  have hw (a b : PairLabels d x) : unfoldBoundary a b = physicalWire (e.symm a) (e.symm b) := by
    rw [physicalWire_eq_unfoldBoundary, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hw n₁ n₂, hw s₁ s₂, row_transfer_eq_overlap]
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  refine Fintype.sum_equiv e _ _ ?_
  intro b
  simp only [physicalPre_eq_pairPre, physicalPost_eq_pairPost, pairOverlap, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply, e]

end

end PC004582

#print axioms PC004582.row_transfer_pairs

/- Vectorization of the registered row transfer and its dephasing action. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped BigOperators ComplexConjugate Matrix Classical

def foldedOperatorEquiv (d x : ℕ) : (Boundary d x → ℂ) ≃ₗ[ℂ] Operators (PairLabels d x) where
  toFun v := fun a b => v (unfoldBoundary a b)
  invFun X := fun a => X (foldedRow a) (foldedColumn a)
  left_inv v := by
    funext a
    exact congrArg v ((foldedIndexEquiv d x).left_inv a)
  right_inv X := by
    ext a b
    have h := (foldedIndexEquiv d x).right_inv (a, b)
    exact congrArg (fun p => X p.1 p.2) h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sandwich {I : Type*} [Fintype I] (A : Operators I) : Operators I →ₗ[ℂ] Operators I where
  toFun X := A * X * Aᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    change A * (c • X) * Aᴴ = c • (A * X * Aᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul]

theorem sandwich_apply {I : Type*} [Fintype I] (A X : Operators I) (i j : I) :
    sandwich A X i j = ∑ a : I, ∑ b : I, A i a * X a b * conj (A j b) := by
  change (A * X * Aᴴ) i j = _
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem sum_double_comm {I J : Type*} [Fintype I] [Fintype J] (h : I → I → J → J → ℂ) :
    (∑ i : I, ∑ j : I, ∑ a : J, ∑ b : J, h i j a b) = ∑ a : J, ∑ b : J, ∑ i : I, ∑ j : I, h i j a b := by
  let F (p : I × I) (q : J × J) := h p.1 p.2 q.1 q.2
  calc
    _ = ∑ p : I × I, ∑ q : J × J, F p q := by simp only [Fintype.sum_prod_type, F]
    _ = ∑ q : J × J, ∑ p : I × I, F p q := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type, F]

theorem row_action_eq_sandwich_dephase {d x : ℕ} (p : GateParameters d) (v : Boundary d x → ℂ) :
    foldedOperatorEquiv d x ((transferMatrix .row (familyGate p)).mulVec v) =
      sandwich (pairPost p) (dephase (pairOverlap p) (sandwich (pairPre p) (foldedOperatorEquiv d x v))) := by
  ext n m
  let X := foldedOperatorEquiv d x v
  let A := pairPre (x := x) p
  let E := pairPost (x := x) p
  let g := pairOverlap (x := x) p
  change (∑ s : Boundary d x, transferMatrix .row (familyGate p) (unfoldBoundary n m) s * v s) =
      sandwich E (dephase g (sandwich A X)) n m
  calc
    _ = ∑ t : PairLabels d x × PairLabels d x,
        transferMatrix .row (familyGate p) (unfoldBoundary n m) (unfoldBoundary t.1 t.2) * X t.1 t.2 := by
      refine Fintype.sum_equiv (foldedIndexEquiv d x) _ _ ?_
      intro s
      have h := (foldedIndexEquiv d x).left_inv s
      change unfoldBoundary (foldedRow s) (foldedColumn s) = s at h
      change _ = transferMatrix .row (familyGate p) (unfoldBoundary n m)
        (unfoldBoundary (foldedRow s) (foldedColumn s)) * v (unfoldBoundary (foldedRow s) (foldedColumn s))
      rw [h]
    _ = ∑ s : PairLabels d x, ∑ t : PairLabels d x, ∑ a : PairLabels d x, ∑ b : PairLabels d x,
          ((E n a * conj (E m b)) * g a b * (A a s * conj (A b t))) * X s t := by
      rw [Fintype.sum_prod_type]
      simp only [row_transfer_pairs, Finset.sum_mul, A, E, g]
    _ = ∑ a : PairLabels d x, ∑ b : PairLabels d x, ∑ s : PairLabels d x, ∑ t : PairLabels d x,
          ((E n a * conj (E m b)) * g a b * (A a s * conj (A b t))) * X s t := sum_double_comm _
    _ = _ := by
      simp only [sandwich_apply, dephase, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      ring

end

end PC004582

#print axioms PC004582.row_action_eq_sandwich_dephase

/- Equal echo patterns give exactly the same memory branch for every gate. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped ComplexConjugate Matrix Classical

private theorem phase_inner_product {d : ℕ} (J : ℝ) (k a b : Fin d) :
    conj (twoSitePhase J (k, b)) * twoSitePhase J (k, a) =
      Complex.exp (Complex.I * (↑(J * spinWeight k * (spinWeight a - spinWeight b)) : ℂ)) := by
  unfold twoSitePhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private theorem memoryVertex_inner_depends_on_difference {d : ℕ} (p : GateParameters d)
    (s t : Fin d × Fin d) (h : difference s = difference t) :
    (memoryVertex p s.2)ᴴ * memoryVertex p s.1 = (memoryVertex p t.2)ᴴ * memoryVertex p t.1 := by
  let C := p.1.2.1.valᵀ
  let B := p.1.1.2.valᵀ
  let D (a : Fin d) := Matrix.diagonal (fun k => twoSitePhase p.2 (k, a))
  have hC : Cᴴ * C = 1 := Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.transpose_mem_unitaryGroup_iff.mpr p.1.2.1.property)
  have hc (a b : Fin d) : (memoryVertex p b)ᴴ * memoryVertex p a = Bᴴ * ((D b)ᴴ * D a) * B := by
    change (C * D b * B)ᴴ * (C * D a * B) = _
    simp only [Matrix.conjTranspose_mul]
    calc
      _ = Bᴴ * ((D b)ᴴ * (Cᴴ * C) * D a) * B := by noncomm_ring
      _ = _ := by rw [hC, mul_one]
  have hdiff : spinWeight s.1 - spinWeight s.2 = spinWeight t.1 - spinWeight t.2 := by
    have h' : (s.1.val : ℝ) - (s.2.val : ℝ) = (t.1.val : ℝ) - (t.2.val : ℝ) := by
      simpa only [difference, Int.cast_sub, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) h
    unfold spinWeight
    linarith
  have hm : (D s.2)ᴴ * D s.1 = (D t.2)ᴴ * D t.1 := by
    unfold D
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext k
    change conj (twoSitePhase p.2 (k, s.2)) * twoSitePhase p.2 (k, s.1) =
      conj (twoSitePhase p.2 (k, t.2)) * twoSitePhase p.2 (k, t.1)
    rw [phase_inner_product, phase_inner_product, hdiff]
  rw [hc, hc, hm]

def pairedMemoryEcho {d x : ℕ} (p : GateParameters d) (s : PairLabels d x) : Matrix (Fin d) (Fin d) ℂ :=
  (memoryPath p fun i => (s i).2)ᴴ * memoryPath p (fun i => (s i).1)

theorem branchMatrix_eq_pairedMemoryEcho {d x : ℕ} (p : GateParameters d) (a : PhysicalBoundary d x) :
    branchMatrix p a = pairedMemoryEcho p (physicalPairsEquiv d x a) := branchMatrix_eq_echo p a

private theorem pairedMemoryEcho_succ {d x : ℕ} (p : GateParameters d) (s : PairLabels d (x + 1)) :
    pairedMemoryEcho p s = (memoryPath p fun i : Fin x => (s i.castSucc).2)ᴴ *
      ((memoryVertex p (s (Fin.last x)).2)ᴴ * memoryVertex p (s (Fin.last x)).1) *
        memoryPath p (fun i : Fin x => (s i.castSucc).1) := by
  unfold pairedMemoryEcho memoryPath
  rw [stripProduct_succ, stripProduct_succ, Matrix.conjTranspose_mul]
  noncomm_ring

private theorem difference_eq_zero_iff {d : ℕ} (s : Fin d × Fin d) : difference s = 0 ↔ s.1 = s.2 := by
  unfold difference
  rw [sub_eq_zero]
  exact ⟨fun h => Fin.ext (by exact_mod_cast h), fun h => by rw [h]⟩

theorem pairedMemoryEcho_eq_of_pattern {d x : ℕ} (p : GateParameters d) (s t : PairLabels d x)
    (h : EchoPatternEq s t) : pairedMemoryEcho p s = pairedMemoryEcho p t := by
  induction x with
  | zero => simp [pairedMemoryEcho, memoryPath]
  | succ x ih =>
    let i := Fin.last x
    have hs : EchoPatternEq (fun j : Fin x => s j.castSucc) (fun j : Fin x => t j.castSucc) :=
      ⟨fun j => h.1 j.castSucc, fun j k hjk hne => h.2 j.castSucc k.castSucc hjk hne⟩
    rw [pairedMemoryEcho_succ, pairedMemoryEcho_succ]
    by_cases hz : (s i).1 = (s i).2
    · have ht : (t i).1 = (t i).2 := (difference_eq_zero_iff (t i)).mp
        ((h.1 i).symm.trans ((difference_eq_zero_iff (s i)).mpr hz))
      have hu (a : Fin d) : (memoryVertex p a)ᴴ * memoryVertex p a = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (memoryVertex_unitary p a)
      change _ * ((memoryVertex p (s i).2)ᴴ * memoryVertex p (s i).1) * _ =
        _ * ((memoryVertex p (t i).2)ᴴ * memoryVertex p (t i).1) * _
      rw [hz, ht, hu, hu, mul_one, mul_one]
      exact ih _ _ hs
    · have he (j : Fin x) : s j.castSucc = t j.castSucc := by
        apply h.2 j.castSucc i _ hz
        show j.val < x
        exact j.isLt
      have hleft : (fun j : Fin x => (s j.castSucc).1) = (fun j : Fin x => (t j.castSucc).1) :=
        funext fun j => congrArg Prod.fst (he j)
      have hright : (fun j : Fin x => (s j.castSucc).2) = (fun j : Fin x => (t j.castSucc).2) :=
        funext fun j => congrArg Prod.snd (he j)
      rw [hleft, hright, memoryVertex_inner_depends_on_difference p _ _ (h.1 i)]

theorem pairOverlap_eq_one_of_pattern {d x : ℕ} (hd : 0 < d) (p : GateParameters d) (s t : PairLabels d x)
    (h : EchoPatternEq s t) : pairOverlap p s t = 1 := by
  let a := (physicalPairsEquiv d x).symm s
  let b := (physicalPairsEquiv d x).symm t
  have he : branchUnitary p a = branchUnitary p b := by
    apply Subtype.ext
    change branchMatrix p a = branchMatrix p b
    rw [branchMatrix_eq_pairedMemoryEcho, branchMatrix_eq_pairedMemoryEcho]
    simpa only [a, b, Equiv.apply_symm_apply] using pairedMemoryEcho_eq_of_pattern p s t h
  change memoryOverlap (branchUnitary p a) (branchUnitary p b) = 1
  rw [he, memoryOverlap_self hd]

end

end PC004582

#print axioms PC004582.pairOverlap_eq_one_of_pattern

/- Conjugate the registered row transfer to the dephasing spectral problem. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped BigOperators ComplexConjugate Matrix Classical

private theorem sandwich_mul_apply {I : Type*} [Fintype I] (A B X : Operators I) :
    sandwich (A * B) X = sandwich A (sandwich B X) := by
  change A * B * X * (A * B)ᴴ = A * (B * X * Bᴴ) * Aᴴ
  simp only [Matrix.conjTranspose_mul, mul_assoc]

private theorem sandwich_one_apply {I : Type*} [Fintype I] [DecidableEq I] (X : Operators I) :
    sandwich 1 X = X := by
  change 1 * X * (1 : Operators I)ᴴ = X
  simp

private theorem hsSquared_eq_trace {I : Type*} [Fintype I] (X : Operators I) :
    hsSquared X = (X * Xᴴ).trace.re := by
  rw [hsSquared, Fintype.sum_prod_type, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j : I, ‖X i j‖ ^ 2) = ((X * Xᴴ) i i).re
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem hsSquared_sandwich_unitary {I : Type*} [Fintype I] [DecidableEq I] (U : Operators I)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (X : Operators I) : hsSquared (sandwich U X) = hsSquared X := by
  have hu : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [hsSquared_eq_trace, hsSquared_eq_trace]
  change (U * X * Uᴴ * (U * X * Uᴴ)ᴴ).trace.re = _
  have he : U * X * Uᴴ * (U * X * Uᴴ)ᴴ = U * (X * Xᴴ) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = U * (X * (Uᴴ * U) * Xᴴ) * Uᴴ := by noncomm_ring
      _ = _ := by rw [hu, mul_one]
  rw [he, Matrix.trace_mul_comm (U * (X * Xᴴ)) Uᴴ, ← mul_assoc, hu, one_mul]

private def unitarySandwich {I : Type*} [Fintype I] [DecidableEq I] (U : Matrix.unitaryGroup I ℂ) :
    Operators I ≃ₗ[ℂ] Operators I where
  toLinearMap := sandwich U.val
  invFun := sandwich U.valᴴ
  left_inv X := by
    change sandwich U.valᴴ (sandwich U.val X) = X
    have hu : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
    rw [← sandwich_mul_apply, hu, sandwich_one_apply]
  right_inv X := by
    change sandwich U.val (sandwich U.valᴴ X) = X
    have hu : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
    rw [← sandwich_mul_apply, hu, sandwich_one_apply]

theorem foldedOperator_mem_suffix_iff {d x : ℕ} (hd : 0 < d) (v : Boundary d x → ℂ) :
    foldedOperatorEquiv d x v ∈ suffixSpace d x ↔ v ∈ pairingSpace d x := by
  let F := foldedOperatorEquiv d x
  let c (k : Fin (x + 1)) := ((d : ℂ)⁻¹) ^ (lastPairs k).card
  have hc (k : Fin (x + 1)) : c k ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (by exact_mod_cast hd.ne'))
  have hP (k : Fin (x + 1)) : F.symm (pairingProduct (lastPairs k)) = c k • pairingVector d x k := by
    funext a
    exact pairingProduct_lastPairs k a
  have hforward : suffixSpace d x ≤ (pairingSpace d x).comap F.symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro P ⟨S, hS, rfl⟩
    obtain ⟨k, rfl⟩ := suffix_is_lastPairs S hS
    change F.symm (pairingProduct (lastPairs k)) ∈ pairingSpace d x
    rw [hP]
    exact (pairingSpace d x).smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  have hback : pairingSpace d x ≤ (suffixSpace d x).comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro f ⟨k, rfl⟩
    change F (pairingVector d x k) ∈ suffixSpace d x
    have he : pairingProduct (lastPairs k) = c k • F (pairingVector d x k) := by
      simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul] using congrArg F (hP k)
    have he' : F (pairingVector d x k) = (c k)⁻¹ • pairingProduct (lastPairs k) := by
      rw [he, smul_smul, inv_mul_cancel₀ (hc k), one_smul]
    rw [he']
    exact (suffixSpace d x).smul_mem _ (Submodule.subset_span ⟨lastPairs k, lastPairs_isSuffix k, rfl⟩)
  constructor
  · intro h
    have hv : F.symm (F v) ∈ pairingSpace d x := hforward h
    simpa only [LinearEquiv.symm_apply_apply] using hv
  · exact fun h => hback h

private def pairPostUnitary {d x : ℕ} (p : GateParameters d) : Matrix.unitaryGroup (PairLabels d x) ℂ :=
  ⟨pairPost p, pairedRotation_unitary _⟩

def echoRotation {d x : ℕ} (p : GateParameters d) : Operators (PairLabels d x) →ₗ[ℂ] Operators (PairLabels d x) :=
  sandwich (pairPre p * pairPost p)

def echoLocalRotation {d : ℕ} (p : GateParameters d) : LocalUnitary d :=
  (⟨p.1.1.1.valᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr p.1.1.1.property⟩ : LocalUnitary d) *
    ⟨p.1.2.2.valᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr p.1.2.2.property⟩

theorem echoRotation_eq_paired {d x : ℕ} (p : GateParameters d) :
    echoRotation (x := x) p = sandwich (pairedRotation (echoLocalRotation p)) := by
  unfold echoRotation pairPre pairPost echoLocalRotation
  rw [pairedRotation_mul]

def rowEchoEquiv {d x : ℕ} (p : GateParameters d) : (Boundary d x → ℂ) ≃ₗ[ℂ] Operators (PairLabels d x) :=
  (foldedOperatorEquiv d x).trans (unitarySandwich (pairPostUnitary p)).symm

theorem rowEchoEquiv_transfer {d x : ℕ} (p : GateParameters d) (v : Boundary d x → ℂ) :
    rowEchoEquiv p ((transferMatrix .row (familyGate p)).mulVec v) =
      dephase (pairOverlap p) (echoRotation p (rowEchoEquiv p v)) := by
  let F := foldedOperatorEquiv d x
  let E := pairPostUnitary (x := x) p
  change (unitarySandwich E).symm (F ((transferMatrix .row (familyGate p)).mulVec v)) = _
  rw [show F ((transferMatrix .row (familyGate p)).mulVec v) =
      unitarySandwich E (dephase (pairOverlap p) (sandwich (pairPre p) (F v))) from row_action_eq_sandwich_dephase p v,
    LinearEquiv.symm_apply_apply]
  congr 1
  change sandwich (pairPre p) (F v) = sandwich (pairPre p * E.val) ((unitarySandwich E).symm (F v))
  rw [sandwich_mul_apply]
  exact congrArg (sandwich (pairPre p)) ((unitarySandwich E).apply_symm_apply (F v)).symm

private theorem sandwich_pairPost_fixes_suffix {d x : ℕ} (p : GateParameters d)
    (X : Operators (PairLabels d x)) (hX : X ∈ suffixSpace d x) : sandwich (pairPost p) X = X :=
  map_fixes_suffixSpace _ (fun S _ => pairedRotation_fixes_pairingProduct _ S) hX

theorem rowEchoEquiv_mem_suffix_iff {d x : ℕ} (hd : 0 < d) (p : GateParameters d) (v : Boundary d x → ℂ) :
    rowEchoEquiv p v ∈ suffixSpace d x ↔ v ∈ pairingSpace d x := by
  let F := foldedOperatorEquiv d x
  let E := unitarySandwich (pairPostUnitary (x := x) p)
  rw [← foldedOperator_mem_suffix_iff hd]
  change E.symm (F v) ∈ suffixSpace d x ↔ F v ∈ suffixSpace d x
  constructor
  · intro h
    have he : E (E.symm (F v)) = E.symm (F v) := sandwich_pairPost_fixes_suffix p _ h
    rw [LinearEquiv.apply_symm_apply] at he
    exact he.symm ▸ h
  · intro h
    have he : E (F v) = F v := sandwich_pairPost_fixes_suffix p _ h
    have hz : E.symm (F v) = F v := by
      calc
        _ = E.symm (E (F v)) := congrArg E.symm he.symm
        _ = _ := E.symm_apply_apply (F v)
    rwa [hz]

theorem row_hasOnlyPairingEigenvectors_of_echo {d x : ℕ} (hd : 2 ≤ d) (p : GateParameters d)
    (hbad : ∀ i j, ¬EchoPatternEq i j → ‖pairOverlap (x := x) p i j‖ < 1)
    (hcoeff : ∀ (X : Operators (PairLabels d x)) (z : ℂ),
      EchoSupported X → echoRotation p X = z • X → ∃ c : Finset (Fin x) → ℂ, X = ∑ S, c S • pairingProduct S) :
    hasOnlyPairingEigenvectors (transferMatrix (x := x) .row (familyGate p)) := by
  intro z v hv
  let E := rowEchoEquiv (x := x) p
  have hpos : 0 < d := by omega
  have hv' : E v ≠ 0 := fun h => hv (E.injective (h.trans E.map_zero.symm))
  have hrotation : ∀ X : Operators (PairLabels d x), hsSquared (echoRotation p X) = hsSquared X :=
    hsSquared_sandwich_unitary _ (mul_mem (pairedRotation_unitary _) (pairedRotation_unitary _))
  have hfix (S : Finset (Fin x)) (_ : IsSuffix S) : echoRotation p (pairingProduct S) = pairingProduct S := by
    unfold echoRotation
    rw [sandwich_mul_apply]
    have ha : sandwich (pairPre p) (pairingProduct S) = pairingProduct S := pairedRotation_fixes_pairingProduct _ _
    have hb : sandwich (pairPost p) (pairingProduct S) = pairingProduct S := pairedRotation_fixes_pairingProduct _ _
    rw [hb, ha]
  have hbound (i j : PairLabels d x) : ‖pairOverlap p i j‖ ≤ 1 := norm_memoryOverlap_le hpos _ _
  have heigen : (transferMatrix (x := x) .row (familyGate p)).mulVec v = z • v ↔
      dephase (pairOverlap p) (echoRotation p (E v)) = z • E v := by
    rw [← rowEchoEquiv_transfer p v, ← E.map_smul]
    exact (E.injective.eq_iff).symm
  rw [heigen, peripheral_echo_eq_suffix hd _ _ hrotation hfix hbound (pairOverlap_eq_one_of_pattern hpos p)
    hbad hcoeff _ hv', rowEchoEquiv_mem_suffix_iff hpos]

end

end PC004582

#print axioms PC004582.row_hasOnlyPairingEigenvectors_of_echo

/- Peripheral eigenoperators commute with the site differences and their rotations. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped Matrix Classical

def differenceMatrix {d x : ℕ} (i : Fin x) : Operators (PairLabels d x) :=
  Matrix.diagonal fun a => (difference (a i) : ℂ)

theorem echoSupported_commute_difference {d x : ℕ} (X : Operators (PairLabels d x))
    (hX : EchoSupported X) (i : Fin x) : Commute X (differenceMatrix i) := by
  show X * differenceMatrix i = differenceMatrix i * X
  ext a b
  unfold differenceMatrix
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases he : difference (a i) = difference (b i)
  · rw [he, mul_comm]
  · have hz := hX a b (fun h => he (h.1 i))
    rw [hz, zero_mul, mul_zero]

private theorem sandwich_apply_mul_of_unitary {I : Type*} [Fintype I] [DecidableEq I]
    (U : Operators I) (hU : U ∈ Matrix.unitaryGroup I ℂ) (A B : Operators I) :
    sandwich U (A * B) = sandwich U A * sandwich U B := by
  have hu : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  change U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ)
  calc
    _ = U * (A * (Uᴴ * U) * B) * Uᴴ := by rw [hu, mul_one]
    _ = _ := by noncomm_ring

theorem echo_eigen_commute_rotated_difference {d x : ℕ} (p : GateParameters d)
    (X : Operators (PairLabels d x)) {z : ℂ} (hz : z ≠ 0)
    (hX : EchoSupported X) (he : echoRotation p X = z • X) (i : Fin x) :
    Commute X (echoRotation p (differenceMatrix i)) := by
  let U := pairPre (x := x) p * pairPost p
  have hu : U ∈ Matrix.unitaryGroup (PairLabels d x) ℂ :=
    mul_mem (pairedRotation_unitary _) (pairedRotation_unitary _)
  let D := differenceMatrix (d := d) i
  have h := congrArg (sandwich U) (echoSupported_commute_difference X hX i).eq
  rw [sandwich_apply_mul_of_unitary U hu, sandwich_apply_mul_of_unitary U hu] at h
  change echoRotation p X * echoRotation p D = echoRotation p D * echoRotation p X at h
  rw [he, Matrix.smul_mul, Matrix.mul_smul] at h
  exact smul_right_injective (Operators (PairLabels d x)) hz h

end

end PC004582

#print axioms PC004582.echo_eigen_commute_rotated_difference

/- The two commuting constraints are local to each mirror pair. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped BigOperators Matrix Classical

def localPairOperator {d x : ℕ} (i : Fin x) (A : Operators (Wire d)) : Operators (PairLabels d x) :=
  productMatrix (fun j => if j = i then A else 1)

def pairDifference (d : ℕ) : Operators (Wire d) := Matrix.diagonal fun a => (difference a : ℂ)

theorem differenceMatrix_eq_local {d x : ℕ} (i : Fin x) :
    differenceMatrix (d := d) i = localPairOperator i (pairDifference d) := by
  classical
  ext a b
  by_cases hab : a = b
  · subst b
    rw [differenceMatrix, Matrix.diagonal_apply_eq]
    change _ = ∏ j : Fin x, (if j = i then pairDifference d else 1 : Operators (Wire d)) (a j) (a j)
    rw [Finset.prod_eq_single i]
    · simp [pairDifference]
    · intro j _ hj
      simp [hj]
    · simp
  · rw [differenceMatrix, Matrix.diagonal_apply_ne _ hab]
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by
      by_contra! h
      exact hab (funext h)
    symm
    change (∏ k : Fin x, (if k = i then pairDifference d else 1 : Operators (Wire d)) (a k) (b k)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    by_cases hji : j = i
    · subst j
      simpa only [ite_true, pairDifference] using Matrix.diagonal_apply_ne
        (fun a : Wire d => (difference a : ℂ)) hj
    · simp [hji, hj]

theorem pairedRotation_sandwich_local {d x : ℕ} (U : LocalUnitary d) (i : Fin x) (A : Operators (Wire d)) :
    sandwich (pairedRotation U) (localPairOperator i A) =
      localPairOperator i (sandwich (pairRotation U) A) := by
  change pairedRotation U * localPairOperator i A * (pairedRotation U)ᴴ = _
  unfold pairedRotation localPairOperator
  rw [productMatrix_adjoint, productMatrix_mul (fun _ : Fin x => pairRotation U), productMatrix_mul]
  congr 1
  funext j
  by_cases hji : j = i
  · simp only [hji, ite_true]
    rfl
  · have hU : pairRotation U * (pairRotation U)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (pairRotation_unitary U)
    simp only [hji, ite_false, mul_one, hU]

theorem echo_eigen_commute_local_differences {d x : ℕ} (p : GateParameters d)
    (X : Operators (PairLabels d x)) {z : ℂ} (hz : z ≠ 0)
    (hs : EchoSupported X) (he : echoRotation p X = z • X) (i : Fin x) :
    Commute X (localPairOperator i (pairDifference d)) ∧
      Commute X (localPairOperator i (sandwich (pairRotation (echoLocalRotation p)) (pairDifference d))) := by
  have h₁ := echoSupported_commute_difference X hs i
  have h₂ := echo_eigen_commute_rotated_difference p X hz hs he i
  rw [differenceMatrix_eq_local] at h₁
  rw [echoRotation_eq_paired, differenceMatrix_eq_local, pairedRotation_sandwich_local] at h₂
  exact ⟨h₁, h₂⟩

end

end PC004582

#print axioms PC004582.echo_eigen_commute_local_differences

/- The innermost unequal pair determines the end of the memory word. -/
namespace PC004582

abbrev EchoHistory (d : ℕ) := List (Fin d × Fin d) × {k : ℤ // k ≠ 0}

def prependHistory {d : ℕ} (p : Fin d × Fin d) : Option (EchoHistory d) → Option (EchoHistory d)
  | none => if h : difference p = 0 then none else some ([], ⟨difference p, h⟩)
  | some (outer, centre) => some (p :: outer, centre)

def echoHistory {d : ℕ} : {x : ℕ} → PairLabels d x → Option (EchoHistory d)
  | 0, _ => none
  | _ + 1, s => prependHistory (s 0) (echoHistory (Fin.tail s))

@[simp] theorem echoHistory_cons {d n : ℕ} (p : Fin d × Fin d) (s : PairLabels d n) :
    echoHistory (Fin.cons p s) = prependHistory p (echoHistory s) := by
  rw [echoHistory]
  simp

private theorem echoPatternEq_cons {d n : ℕ} (p q : Fin d × Fin d) (s t : PairLabels d n) :
    EchoPatternEq (Fin.cons p s) (Fin.cons q t) ↔
      EchoPatternEq s t ∧ difference p = difference q ∧
        ((∃ i, difference (s i) ≠ 0) → p = q) := by
  constructor
  · intro h
    refine ⟨⟨fun i => ?_, fun i j hij hn => ?_⟩, ?_, ?_⟩
    · simpa using h.1 i.succ
    · simpa using h.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) (by simpa using hn)
    · simpa using h.1 0
    · rintro ⟨j, hj⟩
      have hne := fun he => hj ((difference_eq_zero_iff (s j)).mpr he)
      simpa using h.2 0 j.succ (Fin.succ_pos j) (by simpa using hne)
  · rintro ⟨h, hdiff, hhead⟩
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hdiff
      · simpa using h.1 j
    · intro i j
      revert i
      refine Fin.cases ?_ (fun l => ?_) j
      · intro i hi
        exact (Nat.not_lt_zero _ hi).elim
      · intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · intro _ hne
          have hn : (s l).1 ≠ (s l).2 := by simpa using hne
          simpa using hhead ⟨l, mt (difference_eq_zero_iff (s l)).mp hn⟩
        · intro hi hn
          simpa using h.2 k l (Fin.succ_lt_succ_iff.mp hi) (by simpa using hn)

theorem echoHistory_eq_none_iff {d n : ℕ} (s : PairLabels d n) :
    echoHistory s = none ↔ ∀ i, difference (s i) = 0 := by
  induction n with
  | zero =>
    exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ n ih =>
    let p := s 0
    let t := Fin.tail s
    change prependHistory p (echoHistory t) = none ↔ ∀ i, difference (s i) = 0
    constructor
    · intro he
      have ht : echoHistory t = none := by
        cases h : echoHistory t with
        | none => rfl
        | some w => rcases w with ⟨u, k⟩; simp [h, prependHistory] at he
      have hp : difference p = 0 := by
        rw [ht, prependHistory] at he
        split at he
        · assumption
        · contradiction
      exact fun i => Fin.cases hp (fun j => (ih t).mp ht j) i
    · intro h
      rw [(ih t).mpr (fun j => h j.succ), prependHistory, dite_eq_left (h 0)]

private theorem prependHistory_eq_iff {d : ℕ} (p q : Fin d × Fin d) (u v : Option (EchoHistory d)) :
    prependHistory p u = prependHistory q v ↔
      u = v ∧ difference p = difference q ∧ (u ≠ none → p = q) := by
  cases u with
  | none =>
    cases v with
    | none =>
      by_cases hp : difference p = 0 <;> by_cases hq : difference q = 0
      · simp [prependHistory, hp, hq]
      · simp [prependHistory, hp, hq, Ne.symm hq]
      · simp [prependHistory, hp, hq]
      · simp [prependHistory, hp, hq, Subtype.ext_iff]
    | some w =>
      rcases w with ⟨ys, z⟩
      by_cases hp : difference p = 0 <;> simp [prependHistory, hp]
  | some w =>
    rcases w with ⟨xs, k⟩
    cases v with
    | none => by_cases hq : difference q = 0 <;> simp [prependHistory, hq]
    | some w =>
      rcases w with ⟨ys, z⟩
      simp only [prependHistory, Option.some.injEq, Prod.mk.injEq, List.cons.injEq]
      exact ⟨fun ⟨⟨hpq, hxy⟩, hkz⟩ => ⟨⟨hxy, hkz⟩, congrArg difference hpq, fun _ => hpq⟩,
        fun ⟨⟨hxy, hkz⟩, _, hpq⟩ => ⟨⟨hpq (by simp), hxy⟩, hkz⟩⟩

theorem echoHistory_eq_iff {d n : ℕ} (s t : PairLabels d n) :
    echoHistory s = echoHistory t ↔ EchoPatternEq s t := by
  induction n with
  | zero => exact ⟨fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun _ => rfl⟩
  | succ n ih =>
    rw [← Fin.cons_self_tail s, ← Fin.cons_self_tail t, echoHistory_cons, echoHistory_cons,
      prependHistory_eq_iff, echoPatternEq_cons, ih]
    simp only [ne_eq, echoHistory_eq_none_iff, not_forall]

end PC004582

#print axioms PC004582.echoHistory_eq_none_iff
#print axioms PC004582.echoHistory_eq_iff

/- A unique reduced word for each history in the two memory generators. -/
namespace PC004582

def spinIndex {d : ℕ} (a : Fin d) : ℤ := 2 * a.val - ((d : ℤ) - 1)

private theorem spinIndex_injective (d : ℕ) : Function.Injective (spinIndex (d := d)) := by
  intro a b h
  apply Fin.ext
  unfold spinIndex at h
  omega

private def phaseRun (k : ℤ) : List (Bool × Bool) :=
  List.replicate k.natAbs (false, decide (0 ≤ k))

private theorem phaseRun_injective : Function.Injective phaseRun := by
  let total (w : List (Bool × Bool)) : ℤ := (w.map fun a => if a.2 then 1 else -1).sum
  have htotal (k : ℤ) : total (phaseRun k) = k := by
    cases k with
    | ofNat n => simp [total, phaseRun, List.sum_replicate]
    | negSucc n =>
      have hn : ¬ 0 ≤ Int.negSucc n := by omega
      simp only [total, phaseRun, hn, decide_false, List.map_replicate, Bool.false_eq_true, ite_false,
        List.sum_replicate, Int.natAbs_negSucc, nsmul_eq_mul]
      omega
  exact fun _ _ h => (htotal _).symm.trans ((congrArg total h).trans (htotal _))

private def inverseRotation : Bool × Bool := (true, false)
private def forwardRotation : Bool × Bool := (true, true)

private def historyLetters {d : ℕ} (centre : ℤ) : List (Fin d × Fin d) → List (Bool × Bool)
  | [] => phaseRun (2 * centre)
  | p :: ps => phaseRun (-spinIndex p.2) ++
      (inverseRotation :: (historyLetters centre ps ++ forwardRotation :: phaseRun (spinIndex p.1)))

private def isPhase (a : Bool × Bool) : Bool := !a.1

private theorem phaseRun_only_phase (k : ℤ) (a : Bool × Bool) (h : a ∈ phaseRun k) : isPhase a := by
  have ha := List.eq_of_mem_replicate h
  simp [isPhase, ha]

private theorem phaseRun_prefix (k : ℤ) (a : Bool × Bool) (xs : List (Bool × Bool))
    (ha : ¬isPhase a) :
    (phaseRun k ++ a :: xs).takeWhile isPhase = phaseRun k := by
  rw [List.takeWhile_append_of_pos (phaseRun_only_phase _), List.takeWhile_cons_of_neg ha, List.append_nil]

private theorem phaseRun_reverse (k : ℤ) : (phaseRun k).reverse = phaseRun k := List.reverse_replicate

private theorem historyLetters_no_rotation_iff {d : ℕ} (c : ℤ) (ps : List (Fin d × Fin d)) :
    inverseRotation ∉ historyLetters c ps ↔ ps = [] := by
  cases ps with
  | nil =>
    simp [historyLetters, phaseRun, inverseRotation, List.mem_replicate]
  | cons p ps =>
    simp [historyLetters]

private theorem historyLetters_injective {d : ℕ} (c e : ℤ) (ps qs : List (Fin d × Fin d))
    (h : historyLetters c ps = historyLetters e qs) : ps = qs ∧ c = e := by
  induction ps generalizing qs with
  | nil =>
    have hnil := (historyLetters_no_rotation_iff e qs).mp (by
      rw [← h]
      exact (historyLetters_no_rotation_iff c []).mpr rfl)
    subst qs
    exact ⟨rfl, by have := phaseRun_injective h; omega⟩
  | cons p ps ih =>
    match qs with
    | [] =>
      exfalso
      have he := (historyLetters_no_rotation_iff c (p :: ps)).mp (by
        rw [h]
        exact (historyLetters_no_rotation_iff e []).mpr rfl)
      contradiction
    | q :: qs =>
      have hneg : phaseRun (-spinIndex p.2) = phaseRun (-spinIndex q.2) := by
        simpa only [historyLetters, phaseRun_prefix _ _ _ (by decide : ¬isPhase inverseRotation)] using
          congrArg (List.takeWhile isPhase) h
      have hpos : phaseRun (spinIndex p.1) = phaseRun (spinIndex q.1) := by
        simpa only [historyLetters, List.reverse_append, List.reverse_cons, phaseRun_reverse,
          List.cons_append, List.append_assoc, List.singleton_append,
          phaseRun_prefix _ _ _ (by decide : ¬isPhase forwardRotation)] using
          congrArg (fun w => w.reverse.takeWhile isPhase) h
      have h₁ := spinIndex_injective d (phaseRun_injective hpos)
      have h₂ := spinIndex_injective d (neg_injective (phaseRun_injective hneg))
      have hpq : p = q := Prod.ext h₁ h₂
      subst q
      have he : historyLetters c ps = historyLetters e qs := by
        change phaseRun (-spinIndex p.2) ++ inverseRotation ::
          (historyLetters c ps ++ forwardRotation :: phaseRun (spinIndex p.1)) =
          phaseRun (-spinIndex p.2) ++ inverseRotation ::
          (historyLetters e qs ++ forwardRotation :: phaseRun (spinIndex p.1)) at h
        exact List.append_cancel_right (List.cons.inj (List.append_cancel_left h)).2
      obtain ⟨rfl, rfl⟩ := ih qs he
      exact ⟨rfl, rfl⟩

private theorem phaseRun_reduced (k : ℤ) : FreeGroup.IsReduced (phaseRun k) :=
  List.isChain_replicate_of_rel _ (fun _ => rfl)

private theorem chain_left_phaseRun (k : ℤ) :
    FreeGroup.IsReduced (phaseRun k ++ [inverseRotation]) := by
  refine (phaseRun_reduced k).append FreeGroup.IsReduced.singleton ?_
  intro x hx y hy
  have hx' := phaseRun_only_phase k x (List.mem_of_mem_getLast? hx)
  simp [isPhase] at hx'
  have hy' : inverseRotation = y := by simpa using hy
  subst y
  simp [hx', inverseRotation]

private theorem chain_right_phaseRun (k : ℤ) :
    FreeGroup.IsReduced (forwardRotation :: phaseRun k) := by
  refine (phaseRun_reduced k).cons ?_
  intro y hy
  have hy' := phaseRun_only_phase k y (List.mem_of_mem_head? hy)
  simp [isPhase] at hy'
  simp [hy', forwardRotation]

private theorem historyLetters_reduced_extended {d : ℕ} (c : ℤ) (hc : c ≠ 0)
    (ps : List (Fin d × Fin d)) :
    FreeGroup.IsReduced (inverseRotation :: historyLetters c ps ++ [forwardRotation]) := by
  induction ps with
  | nil =>
    have hne : phaseRun (2 * c) ≠ [] := by
      simp [phaseRun, hc]
    have hl : FreeGroup.IsReduced (inverseRotation :: phaseRun (2 * c)) := by
      refine (phaseRun_reduced (2 * c)).cons ?_
      intro y hy
      have hy' := phaseRun_only_phase _ y (List.mem_of_mem_head? hy)
      simp [isPhase] at hy'
      simp [hy', inverseRotation]
    have hr : FreeGroup.IsReduced (phaseRun (2 * c) ++ [forwardRotation]) := by
      refine (phaseRun_reduced _).append FreeGroup.IsReduced.singleton ?_
      intro y hy z hz
      have hy' := phaseRun_only_phase _ y (List.mem_of_mem_getLast? hy)
      simp [isPhase] at hy'
      have hz' : forwardRotation = z := by simpa using hz
      subst z
      simp [hy', forwardRotation]
    exact FreeGroup.IsReduced.append_overlap (L₁ := [inverseRotation]) hl hr hne
  | cons p ps ih =>
    let l := phaseRun (-spinIndex p.2)
    let r := phaseRun (spinIndex p.1)
    have hl : FreeGroup.IsReduced (inverseRotation :: l ++ [inverseRotation]) := by
      refine (chain_left_phaseRun _).cons ?_
      intro y hy
      change y ∈ (l ++ [inverseRotation]).head? at hy
      by_cases he : l = []
      · have hy' : inverseRotation = y := by simpa [he] using hy
        subst y
        simp
      · rw [List.head?_append_of_ne_nil _ he] at hy
        have hy' := phaseRun_only_phase _ y (List.mem_of_mem_head? hy)
        simp [isPhase] at hy'
        simp [hy', inverseRotation]
    have hr : FreeGroup.IsReduced (forwardRotation :: r ++ [forwardRotation]) := by
      refine (chain_right_phaseRun _).append FreeGroup.IsReduced.singleton ?_
      intro y hy z hz
      change y ∈ (forwardRotation :: r).getLast? at hy
      have hz' : forwardRotation = z := by simpa using hz
      subst z
      by_cases he : r = []
      · have hy' : forwardRotation = y := by simpa [he] using hy
        subst y
        simp
      · rw [List.getLast?_cons_of_ne_nil he] at hy
        have hy' := phaseRun_only_phase _ y (List.mem_of_mem_getLast? hy)
        simp [isPhase] at hy'
        simp [hy', forwardRotation]
    have left := FreeGroup.IsReduced.append_overlap (L₁ := inverseRotation :: l)
      (L₂ := [inverseRotation]) hl ih (by simp)
    have left' : FreeGroup.IsReduced
        ((inverseRotation :: l ++ [inverseRotation] ++ historyLetters c ps) ++ [forwardRotation]) := by
      simpa only [List.append_eq, List.cons_append, List.append_assoc] using left
    have both := FreeGroup.IsReduced.append_overlap (L₂ := [forwardRotation]) left' hr (by simp)
    simpa only [historyLetters, List.append_eq, List.cons_append, List.append_assoc, List.nil_append, l, r] using both

def historyWord {d : ℕ} : Option (EchoHistory d) → FreeGroup Bool
  | none => 1
  | some (outer, centre) => FreeGroup.mk (historyLetters centre.val outer)

theorem historyWord_injective (d : ℕ) : Function.Injective (historyWord (d := d)) := by
  have hto (p : EchoHistory d) :
      (historyWord (some p)).toWord = historyLetters p.2.val p.1 := by
    obtain ⟨xs, c⟩ := p
    rw [historyWord, FreeGroup.toWord_mk]
    have hin : List.IsInfix (historyLetters c.val xs)
        (inverseRotation :: historyLetters c.val xs ++ [forwardRotation]) :=
      ⟨[inverseRotation], [forwardRotation], rfl⟩
    exact ((historyLetters_reduced_extended c.val c.property xs).infix hin).reduce_eq
  have hne (p : EchoHistory d) : (historyWord (some p)).toWord ≠ [] := by
    rw [hto]
    rcases p with ⟨outer, c⟩
    cases outer with
    | nil => simp [historyLetters, phaseRun, c.property]
    | cons p ps => simp [historyLetters]
  intro p q h
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some q =>
      exact (hne q (by rw [← h]; exact FreeGroup.toWord_one)).elim
  | some p =>
    cases q with
    | none => exact (hne p (by rw [h]; exact FreeGroup.toWord_one)).elim
    | some q =>
      have hw := congrArg FreeGroup.toWord h
      rw [hto p, hto q] at hw
      obtain ⟨he, hc⟩ := historyLetters_injective _ _ _ _ hw
      exact congrArg some (Prod.ext he (Subtype.ext hc))

theorem historyWord_prepend_none {d : ℕ} (p : Fin d × Fin d) :
    historyWord (prependHistory p none) = FreeGroup.of false ^ (2 * difference p : ℤ) := by
  by_cases hp : difference p = 0
  · simp [prependHistory, historyWord, hp]
  · simp only [prependHistory, dite_eq_right hp, historyWord, historyLetters, phaseRun,
      ← FreeGroup.toWord_of_zpow, FreeGroup.mk_toWord]

private theorem mk_phaseRun (k : ℤ) : FreeGroup.mk (phaseRun k) = FreeGroup.of false ^ k := by
  rw [phaseRun, ← FreeGroup.toWord_of_zpow, FreeGroup.mk_toWord]

theorem historyWord_prepend_some {d : ℕ} (p : Fin d × Fin d) (s : EchoHistory d) :
    historyWord (prependHistory p (some s)) =
      FreeGroup.of false ^ (-spinIndex p.2) * (FreeGroup.of true)⁻¹ *
        historyWord (some s) * FreeGroup.of true * FreeGroup.of false ^ spinIndex p.1 := by
  obtain ⟨outer, c⟩ := s
  change FreeGroup.mk (phaseRun (-spinIndex p.2) ++ ([inverseRotation] ++
      (historyLetters c.val outer ++ ([forwardRotation] ++ phaseRun (spinIndex p.1))))) = _
  simp only [← FreeGroup.mul_mk, mk_phaseRun, historyWord]
  have hn : FreeGroup.mk [inverseRotation] = (FreeGroup.of true)⁻¹ := by
    simp [inverseRotation, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  have hp : FreeGroup.mk [forwardRotation] = FreeGroup.of true := rfl
  simp only [hn, hp, mul_assoc]

theorem historyWord_eq_iff {d n : ℕ} (s t : PairLabels d n) :
    historyWord (echoHistory s) = historyWord (echoHistory t) ↔ EchoPatternEq s t :=
  (historyWord_injective d).eq_iff.trans (echoHistory_eq_iff s t)

end PC004582

#print axioms PC004582.historyWord_eq_iff

/- The word of an echo evaluates to its registered memory operator up to conjugation. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped BigOperators ComplexConjugate Matrix

private def unitaryEntryMap (d : ℕ) : LocalUnitary d →* Matrix (Fin d) (Fin d) ℂ where
  toFun U := U.val
  map_one' := rfl
  map_mul' _ _ := rfl

private def circleDiagonal (d : ℕ) : (Fin d → Circle) →* LocalUnitary d where
  toFun f := ⟨Matrix.diagonal (fun k => (f k : ℂ)), by
    apply Matrix.diagonal_mem_unitary.mpr
    rw [Unitary.mem_iff]
    have h (k : Fin d) : (f k : ℂ) * conj (f k : ℂ) = 1 := by
      simp [Complex.mul_conj']
    exact ⟨funext fun k => (mul_comm _ _).trans (h k), funext h⟩⟩
  map_one' := by apply Subtype.ext; simp [Matrix.diagonal_one]
  map_mul' f g := by
    apply Subtype.ext
    change Matrix.diagonal (fun k => (↑(f k * g k) : ℂ)) =
      Matrix.diagonal (fun k => (f k : ℂ)) * Matrix.diagonal (fun k => (g k : ℂ))
    rw [Matrix.diagonal_mul_diagonal]
    rfl

def memoryPhase (d : ℕ) (J : ℝ) : LocalUnitary d :=
  circleDiagonal d (fun k => Circle.exp (J * spinWeight k / 2))

theorem memoryPhase_pow_apply {d : ℕ} (J : ℝ) (e : ℤ) :
    (memoryPhase d J ^ e).val = Matrix.diagonal
      (fun k => Complex.exp (Complex.I * (↑(J * spinWeight k * e / 2) : ℂ))) := by
  rw [memoryPhase, ← map_zpow]
  change Matrix.diagonal (fun k => ((Circle.exp (J * spinWeight k / 2) ^ e : Circle) : ℂ)) = _
  apply congrArg Matrix.diagonal
  funext k
  rw [← Circle.exp_zsmul, Circle.coe_exp, zsmul_eq_mul]
  congr 1
  push_cast
  ring

private theorem memoryPhase_spinIndex {d : ℕ} (J : ℝ) (a : Fin d) :
    (memoryPhase d J ^ spinIndex a).val = Matrix.diagonal (fun k => twoSitePhase J (k, a)) := by
  rw [memoryPhase_pow_apply]
  apply congrArg Matrix.diagonal
  funext k
  unfold twoSitePhase
  congr 2
  simp only [spinIndex, spinWeight]
  push_cast
  ring

def memoryB {d : ℕ} (p : GateParameters d) : LocalUnitary d :=
  ⟨p.1.1.2.valᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr p.1.1.2.property⟩

def memoryC {d : ℕ} (p : GateParameters d) : LocalUnitary d :=
  ⟨p.1.2.1.valᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr p.1.2.1.property⟩

def evaluateWord {G : Type*} [Group G] (K R : G) : FreeGroup Bool →* G :=
  FreeGroup.lift fun b => if b then R else K

@[simp] private theorem evaluateWord_phase {G : Type*} [Group G] (K R : G) :
    evaluateWord K R (FreeGroup.of false) = K := by simp [evaluateWord]

@[simp] private theorem evaluateWord_rotation {G : Type*} [Group G] (K R : G) :
    evaluateWord K R (FreeGroup.of true) = R := by simp [evaluateWord]

theorem map_evaluateWord {G H : Type*} [Group G] [Group H] (f : G →* H) (K R : G)
    (w : FreeGroup Bool) : f (evaluateWord K R w) = evaluateWord (f K) (f R) w := by
  have h : f.comp (evaluateWord K R) = evaluateWord (f K) (f R) := by
    apply FreeGroup.ext_hom
    intro b
    cases b <;> simp
  exact DFunLike.congr_fun h w

private def vertexUnitary {d : ℕ} (p : GateParameters d) (a : Fin d) : LocalUnitary d :=
  memoryC p * memoryPhase d p.2 ^ spinIndex a * memoryB p

private theorem vertexUnitary_val {d : ℕ} (p : GateParameters d) (a : Fin d) :
    (vertexUnitary p a).val = memoryVertex p a := by
  change (memoryC p).val * (memoryPhase d p.2 ^ spinIndex a).val * (memoryB p).val = _
  rw [memoryPhase_spinIndex]
  rfl

private def pathUnitary {d n : ℕ} (p : GateParameters d) (a : Fin n → Fin d) : LocalUnitary d :=
  stripProduct (fun i => vertexUnitary p (a i))

private theorem pathUnitary_val {d n : ℕ} (p : GateParameters d) (a : Fin n → Fin d) :
    (pathUnitary p a).val = memoryPath p a := by
  change unitaryEntryMap d (pathUnitary p a) = _
  unfold pathUnitary memoryPath stripProduct
  rw [map_list_prod, List.map_reverse, List.map_ofFn]
  simp only [unitaryEntryMap, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_def, vertexUnitary_val]

private def echoUnitary {d n : ℕ} (p : GateParameters d) (s : PairLabels d n) : LocalUnitary d :=
  (pathUnitary p fun i => (s i).2)⁻¹ * pathUnitary p (fun i => (s i).1)

private theorem echoUnitary_val {d n : ℕ} (p : GateParameters d) (s : PairLabels d n) :
    (echoUnitary p s).val = pairedMemoryEcho p s := by
  change (pathUnitary p fun i => (s i).2).valᴴ * (pathUnitary p fun i => (s i).1).val =
    pairedMemoryEcho p s
  rw [pathUnitary_val, pathUnitary_val]
  rfl

private theorem echoUnitary_cons {d n : ℕ} (p : GateParameters d) (a : Fin d × Fin d)
    (s : PairLabels d n) :
    echoUnitary p (Fin.cons a s) = (vertexUnitary p a.2)⁻¹ * echoUnitary p s * vertexUnitary p a.1 := by
  unfold echoUnitary pathUnitary
  rw [stripProduct_first, stripProduct_first]
  simp only [Fin.cons_zero, Fin.cons_succ, _root_.mul_inv_rev, mul_assoc]

theorem echoUnitary_eq_word {d n : ℕ} (p : GateParameters d) (s : PairLabels d n) :
    echoUnitary p s = (memoryB p)⁻¹ *
      evaluateWord (memoryPhase d p.2) (memoryB p * memoryC p) (historyWord (echoHistory s)) *
      memoryB p := by
  let B := memoryB p
  let C := memoryC p
  let K := memoryPhase d p.2
  let ev := evaluateWord K (B * C)
  induction n with
  | zero => simp [echoUnitary, pathUnitary, echoHistory, historyWord]
  | succ n ih =>
    rw [← Fin.cons_self_tail s, echoUnitary_cons, echoHistory_cons, ih]
    let a := s 0
    let t := Fin.tail s
    change (C * K ^ spinIndex a.2 * B)⁻¹ *
      (B⁻¹ * ev (historyWord (echoHistory t)) * B) * (C * K ^ spinIndex a.1 * B) =
      B⁻¹ * ev (historyWord (prependHistory a (echoHistory t))) * B
    cases ht : echoHistory t with
    | none =>
      rw [historyWord_prepend_none]
      simp only [historyWord, map_one, map_zpow, ev, evaluateWord_phase]
      change (C * K ^ spinIndex a.2 * B)⁻¹ * (B⁻¹ * 1 * B) *
        (C * K ^ spinIndex a.1 * B) = B⁻¹ * K ^ (2 * difference a : ℤ) * B
      have hk : (2 * difference a : ℤ) = -spinIndex a.2 + spinIndex a.1 := by
        unfold difference spinIndex
        omega
      rw [hk, _root_.zpow_add]
      group
    | some w =>
      rw [historyWord_prepend_some]
      simp only [map_mul, map_inv, map_zpow, ev, evaluateWord_phase, evaluateWord_rotation]
      change (C * K ^ spinIndex a.2 * B)⁻¹ * (B⁻¹ * ev (historyWord (some w)) * B) *
        (C * K ^ spinIndex a.1 * B) = B⁻¹ *
        (K ^ (-spinIndex a.2) * (B * C)⁻¹ * ev (historyWord (some w)) * (B * C) *
          K ^ spinIndex a.1) * B
      group

theorem pairedMemoryEcho_eq_word {d n : ℕ} (p : GateParameters d) (s : PairLabels d n) :
    pairedMemoryEcho p s = (memoryB p).valᴴ *
      (evaluateWord (memoryPhase d p.2) (memoryB p * memoryC p) (historyWord (echoHistory s))).val *
      (memoryB p).val := by
  rw [← echoUnitary_val, echoUnitary_eq_word]
  rfl

end
end PC004582

#print axioms PC004582.memoryPhase_pow_apply
#print axioms PC004582.pairedMemoryEcho_eq_word

/- A nonscalar evaluation of every nonidentity word supplies the strict overlap bound. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped Matrix

def MemoryWordSeparation {d : ℕ} (K R : LocalUnitary d) : Prop :=
  ∀ w : FreeGroup Bool, w ≠ 1 → ∀ z : ℂ, (evaluateWord K R w).val ≠ z • 1

theorem norm_pairOverlap_lt_one_of_word_separation {d n : ℕ} (hd : 0 < d)
    (p : GateParameters d) (hsep : MemoryWordSeparation (memoryPhase d p.2) (memoryB p * memoryC p))
    (s t : PairLabels d n) (hst : ¬EchoPatternEq s t) : ‖pairOverlap p s t‖ < 1 := by
  let a := (physicalPairsEquiv d n).symm s
  let b := (physicalPairsEquiv d n).symm t
  change ‖memoryOverlap (branchUnitary p a) (branchUnitary p b)‖ < 1
  refine lt_of_le_of_ne (norm_memoryOverlap_le hd _ _) ?_
  intro he
  obtain ⟨z, _, hz⟩ := norm_memoryOverlap_eq_one_imp_scalar hd _ _ he
  change branchMatrix p a = z • branchMatrix p b at hz
  rw [branchMatrix_eq_pairedMemoryEcho, branchMatrix_eq_pairedMemoryEcho] at hz
  simp only [a, b, Equiv.apply_symm_apply] at hz
  rw [pairedMemoryEcho_eq_word, pairedMemoryEcho_eq_word] at hz
  let ws := historyWord (echoHistory s)
  let wt := historyWord (echoHistory t)
  let ev := evaluateWord (memoryPhase d p.2) (memoryB p * memoryC p)
  let B := (memoryB p).val
  let S := (ev ws).val
  let T := (ev wt).val
  change Bᴴ * S * B = z • (Bᴴ * T * B) at hz
  have hB : B * Bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (memoryB p).property
  have hT : Tᴴ * T = 1 := Matrix.mem_unitaryGroup_iff'.mp (ev wt).property
  have hcancel (X : Matrix (Fin d) (Fin d) ℂ) :
      Tᴴ * B * (Bᴴ * X * B) * Bᴴ = Tᴴ * X := by
    calc
      _ = Tᴴ * (B * Bᴴ) * X * (B * Bᴴ) := by noncomm_ring
      _ = _ := by rw [hB, mul_one, mul_one]
  have hx := congrArg (fun X => Tᴴ * B * X * Bᴴ) hz
  change Tᴴ * B * (Bᴴ * S * B) * Bᴴ = Tᴴ * B * (z • (Bᴴ * T * B)) * Bᴴ at hx
  rw [Matrix.mul_smul, Matrix.smul_mul, hcancel, hcancel, hT] at hx
  have hw : wt⁻¹ * ws ≠ 1 := by
    intro h
    apply hst
    exact (historyWord_eq_iff s t).mp (inv_mul_eq_one.mp h).symm
  apply hsep _ hw z
  rw [map_mul, map_inv]
  exact hx

end
end PC004582

#print axioms PC004582.norm_pairOverlap_lt_one_of_word_separation

/- Extend the reduced-list certificate to the whole free group. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped Matrix ComplexConjugate

def memoryWitnessUnit (a : Letter) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := unitGenerator a
  inv := unitGenerator a.inverse
  val_inv := unitGenerator_mul_inverse a
  inv_val := by
    have hinv : a.inverse.inverse = a := by cases a <;> rfl
    simpa only [hinv] using unitGenerator_mul_inverse a.inverse

private def symbolLetter : Bool × Bool → Letter
  | (false, true) => .phase
  | (false, false) => .phaseInv
  | (true, true) => .rotation
  | (true, false) => .rotationInv

private theorem symbolLetter_injective : Function.Injective symbolLetter := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;> cases h <;> rfl

private theorem symbolLetter_inverse (a : Bool × Bool) :
    (symbolLetter a).inverse = symbolLetter (a.1, !a.2) := by
  rcases a with ⟨i, s⟩
  cases i <;> cases s <;> rfl

private theorem reduced_symbolLetters {w : List (Bool × Bool)} (h : FreeGroup.IsReduced w) :
    Reduced (w.map symbolLetter) := by
  induction w with
  | nil => trivial
  | cons a tail ih =>
    cases tail with
    | nil => trivial
    | cons b rest =>
      rw [FreeGroup.isReduced_cons_cons] at h
      refine ⟨fun he => ?_, ih h.2⟩
      rw [symbolLetter_inverse] at he
      have hp := symbolLetter_injective he
      have hgen := congrArg Prod.fst hp
      have hsgn := congrArg Prod.snd hp
      change a.1 = b.1 at hgen
      change (!a.2) = b.2 at hsgn
      rw [← h.1 hgen] at hsgn
      cases hs : a.2 <;> simp [hs] at hsgn

theorem memoryWitness_word_not_scalar (w : FreeGroup Bool) (hw : w ≠ 1) (z : ℂ) :
    (evaluateWord (memoryWitnessUnit .phase) (memoryWitnessUnit .rotation) w).val ≠ z • 1 := by
  let letters := w.toWord
  have hred : FreeGroup.IsReduced letters := FreeGroup.isReduced_toWord
  have hne : letters ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hw
  have hval : (evaluateWord (memoryWitnessUnit .phase) (memoryWitnessUnit .rotation) w).val =
      (letters.map fun a => unitGenerator (symbolLetter a)).prod := by
    change Units.coeHom _ (evaluateWord (memoryWitnessUnit .phase) (memoryWitnessUnit .rotation) w) = _
    rw [← show FreeGroup.mk letters = w from FreeGroup.mk_toWord]
    rw [evaluateWord, FreeGroup.lift_mk, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨i, s⟩ _
    cases i <;> cases s <;> rfl
  rw [hval]
  cases hl : letters with
  | nil => exact (hne hl).elim
  | cons a rest =>
    have hh := reduced_symbolLetters (hl ▸ hred)
    simpa only [List.map_cons, List.map_map, Function.comp_def] using
      reduced_unit_word_not_scalar (symbolLetter a) (rest.map symbolLetter) hh z

private theorem complexGenerator_adjoint (a : Letter) : (complexGenerator a)ᴴ = complexGenerator a.inverse := by
  have hg : (gaussianGenerator a)ᴴ = gaussianGenerator a.inverse := by
    cases a <;> decide
  ext i j
  change conj (GaussianInt.toComplex (gaussianGenerator a j i)) =
    GaussianInt.toComplex (gaussianGenerator a.inverse i j)
  rw [← GaussianInt.toComplex_star]
  exact congrArg GaussianInt.toComplex (congrFun (congrFun hg i) j)

theorem unitGenerator_adjoint (a : Letter) : (unitGenerator a)ᴴ = unitGenerator a.inverse := by
  unfold unitGenerator
  rw [Matrix.conjTranspose_smul, complexGenerator_adjoint]
  simp

def memoryWitness (a : Letter) : LocalUnitary 2 :=
  ⟨unitGenerator a, Matrix.mem_unitaryGroup_iff.mpr (by
    change unitGenerator a * (unitGenerator a)ᴴ = 1
    rw [unitGenerator_adjoint, unitGenerator_mul_inverse])⟩

theorem memoryWitness_separates_words : MemoryWordSeparation (memoryWitness .phase) (memoryWitness .rotation) := by
  intro w hw z
  have hu (a : Letter) : Unitary.toUnits (memoryWitness a) = memoryWitnessUnit a :=
    Units.ext rfl
  have he := map_evaluateWord Unitary.toUnits (memoryWitness .phase) (memoryWitness .rotation) w
  rw [hu, hu] at he
  exact fun h => memoryWitness_word_not_scalar w hw z ((congrArg Units.val he).symm.trans h)

end
end PC004582

#print axioms PC004582.memoryWitness_word_not_scalar
#print axioms PC004582.memoryWitness_separates_words

/- Restriction of the memory representation to two invariant coordinate blocks. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped Matrix

private def blockUnitary (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    (Matrix.unitaryGroup I ℂ × Matrix.unitaryGroup J ℂ) →* Matrix.unitaryGroup (I ⊕ J) ℂ where
  toFun p := ⟨Matrix.fromBlocks p.1.val 0 0 p.2.val, by
    have h₁ : p.1.val * p.1.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp p.1.property
    have h₂ : p.2.val * p.2.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp p.2.property
    apply Matrix.mem_unitaryGroup_iff.mpr
    change Matrix.fromBlocks p.1.val 0 0 p.2.val * (Matrix.fromBlocks p.1.val 0 0 p.2.val)ᴴ = 1
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h₁, h₂, Matrix.fromBlocks_one]⟩
  map_one' := by
    apply Subtype.ext
    exact Matrix.fromBlocks_one
  map_mul' p q := by
    apply Subtype.ext
    change Matrix.fromBlocks (p.1.val * q.1.val) 0 0 (p.2.val * q.2.val) =
      Matrix.fromBlocks p.1.val 0 0 p.2.val * Matrix.fromBlocks q.1.val 0 0 q.2.val
    simp [Matrix.fromBlocks_multiply]

private def unitaryReindex {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) : Matrix.unitaryGroup I ℂ →* Matrix.unitaryGroup J ℂ where
  toFun U := ⟨Matrix.reindexRingEquiv ℂ e U.val, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    have hU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
    have he : (Matrix.reindexRingEquiv ℂ e U.val)ᴴ = Matrix.reindexRingEquiv ℂ e U.valᴴ := by
      ext i j
      rfl
    change Matrix.reindexRingEquiv ℂ e U.val * (Matrix.reindexRingEquiv ℂ e U.val)ᴴ = 1
    rw [he, ← map_mul, hU, map_one]⟩
  map_one' := Subtype.ext (map_one (Matrix.reindexRingEquiv ℂ e))
  map_mul' p q := Subtype.ext (map_mul (Matrix.reindexRingEquiv ℂ e) p.val q.val)

def indexedBlockUnitary {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] (e : I ⊕ J ≃ D) :
    (Matrix.unitaryGroup I ℂ × Matrix.unitaryGroup J ℂ) →* Matrix.unitaryGroup D ℂ :=
  (unitaryReindex e).comp (blockUnitary I J)

private theorem evaluateWord_prod_fst {G H : Type*} [Group G] [Group H] (a b : G × H)
    (w : FreeGroup Bool) : (evaluateWord a b w).1 = evaluateWord a.1 b.1 w :=
  map_evaluateWord (MonoidHom.fst G H) a b w

theorem indexedBlockWord_scalar_imp_first_scalar {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] (e : I ⊕ J ≃ D)
    (a b : Matrix.unitaryGroup I ℂ × Matrix.unitaryGroup J ℂ) (w : FreeGroup Bool) (z : ℂ)
    (h : (evaluateWord (indexedBlockUnitary e a) (indexedBlockUnitary e b) w).val = z • 1) :
    (evaluateWord a.1 b.1 w).val = z • 1 := by
  rw [← map_evaluateWord (indexedBlockUnitary e)] at h
  rw [← evaluateWord_prod_fst a b w]
  ext i j
  have he := congrFun (congrFun h (e (Sum.inl i))) (e (Sum.inl j))
  simpa [indexedBlockUnitary, unitaryReindex, blockUnitary, Matrix.reindexRingEquiv,
    Matrix.reindex_apply, Matrix.one_apply, e.injective.eq_iff] using he

end
end PC004582

#print axioms PC004582.indexedBlockWord_scalar_imp_first_scalar

/- Scalar phases on the generators preserve separation of the memory words. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped Matrix

private theorem constant_circleDiagonal {d : ℕ} (c : Circle) :
    (circleDiagonal d (fun _ => c)).val = (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [circleDiagonal]
  · simp [circleDiagonal, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

def scaleUnitary (d : ℕ) : (Circle × LocalUnitary d) →* LocalUnitary d where
  toFun p := circleDiagonal d (fun _ => p.1) * p.2
  map_one' := by
    change circleDiagonal d 1 * 1 = 1
    rw [map_one, mul_one]
  map_mul' p q := by
    apply Subtype.ext
    change (circleDiagonal d (fun _ => p.1 * q.1)).val * (p.2.val * q.2.val) =
      ((circleDiagonal d (fun _ => p.1)).val * p.2.val) *
        ((circleDiagonal d (fun _ => q.1)).val * q.2.val)
    simp only [constant_circleDiagonal, Circle.coe_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
    rw [mul_comm (p.1 : ℂ) (q.1 : ℂ)]

theorem scaleUnitary_val {d : ℕ} (c : Circle) (U : LocalUnitary d) :
    (scaleUnitary d (c, U)).val = (c : ℂ) • U.val := by
  change (circleDiagonal d (fun _ => c)).val * U.val = _
  rw [constant_circleDiagonal, Matrix.smul_mul, one_mul]

theorem MemoryWordSeparation.scale {d : ℕ} {K R : LocalUnitary d} (h : MemoryWordSeparation K R)
    (c e : Circle) : MemoryWordSeparation (scaleUnitary d (c, K)) (scaleUnitary d (e, R)) := by
  intro w hw z hz
  let P := evaluateWord (c, K) (e, R) w
  have hp : P.2 = evaluateWord K R w :=
    map_evaluateWord (MonoidHom.snd Circle (LocalUnitary d)) (c, K) (e, R) w
  rw [← map_evaluateWord (scaleUnitary d)] at hz
  change (scaleUnitary d P).val = z • 1 at hz
  rw [show P = (P.1, P.2) from rfl, scaleUnitary_val, hp] at hz
  have hne : (P.1 : ℂ) ≠ 0 := by
    intro hp
    have hn := Circle.norm_coe P.1
    rw [hp, norm_zero] at hn
    exact zero_ne_one hn
  have hz' := congrArg (fun X : Matrix (Fin d) (Fin d) ℂ => (↑P.1 : ℂ)⁻¹ • X) hz
  exact h w hw _ (by simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using hz')

end
end PC004582

#print axioms PC004582.MemoryWordSeparation.scale

/- Place the two-dimensional witness at adjacent registered spin weights. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped ComplexConjugate Matrix

private theorem phaseWitness_diagonal : ∃ g : Fin 2 → Circle, memoryWitness .phase = circleDiagonal 2 g := by
  let U := memoryWitness .phase
  let f (i : Fin 2) := U.val i i
  have hdiag : U.val = Matrix.diagonal f := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [f]
    · rw [Matrix.diagonal_apply_ne _ h]
      change (unitGenerator .phase) i j = 0
      simp only [unitGenerator, Matrix.smul_apply, smul_eq_mul, complexGenerator, RingHom.mapMatrix_apply]
      have hz : gaussianGenerator .phase i j = 0 := by
        fin_cases i <;> fin_cases j <;> first | contradiction | rfl
      change ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ * GaussianInt.toComplex (gaussianGenerator .phase i j) = 0
      rw [hz, map_zero, mul_zero]
  have hf := U.property
  rw [hdiag, Matrix.diagonal_mem_unitary, Unitary.mem_iff] at hf
  have hnorm (i : Fin 2) : ‖f i‖ = 1 := by
    have he : f i * conj (f i) = 1 := congrFun hf.2 i
    rw [Complex.mul_conj'] at he
    have hsq : ‖f i‖ ^ 2 = 1 := by exact_mod_cast he
    nlinarith [norm_nonneg (f i)]
  let g (i : Fin 2) : Circle := ⟨f i, mem_sphere_zero_iff_norm.mpr (hnorm i)⟩
  exact ⟨g, Subtype.ext hdiag⟩

private theorem splitCircleDiagonal {n m : ℕ} (f : Fin (n + m) → Circle) :
    circleDiagonal (n + m) f =
      indexedBlockUnitary finSumFinEquiv
        (circleDiagonal n (fun i => f (Fin.castAdd m i)), circleDiagonal m (fun i => f (Fin.natAdd n i))) := by
  apply Subtype.ext
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  change (Matrix.diagonal fun k => (f k : ℂ)) (finSumFinEquiv i) (finSumFinEquiv j) =
    Matrix.fromBlocks (Matrix.diagonal fun k => (f (Fin.castAdd m k) : ℂ)) 0 0
      (Matrix.diagonal fun k => (f (Fin.natAdd n k) : ℂ))
      (finSumFinEquiv.symm (finSumFinEquiv i)) (finSumFinEquiv.symm (finSumFinEquiv j))
  simp only [Equiv.symm_apply_apply]
  cases i <;> cases j <;>
    simp [Matrix.diagonal_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  all_goals
    intro he
    have hn := congrArg Fin.val he
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hn
    omega

theorem memoryWordSeparation_exists {d : ℕ} (hd : 2 ≤ d) :
    ∃ (J : ℝ) (R : LocalUnitary d), MemoryWordSeparation (memoryPhase d J) R := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = 2 + m := ⟨d - 2, by omega⟩
  obtain ⟨g, hg⟩ := phaseWitness_diagonal
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (g 1 / g 0)
  let J := 2 * θ
  let f (i : Fin (2 + m)) := Circle.exp (J * spinWeight i / 2)
  let c := f (Fin.castAdd m (0 : Fin 2)) / g 0
  have hspin : J * spinWeight (Fin.castAdd m (1 : Fin 2)) / 2 =
      J * spinWeight (Fin.castAdd m (0 : Fin 2)) / 2 + θ := by
    simp only [spinWeight, Fin.val_castAdd]
    dsimp [J]
    norm_num [Fin.val_one]
    ring
  have hpair (i : Fin 2) : f (Fin.castAdd m i) = c * g i := by
    fin_cases i
    · change f (Fin.castAdd m (0 : Fin 2)) = c * g 0
      simp [c]
    · change Circle.exp (J * spinWeight (Fin.castAdd m (1 : Fin 2)) / 2) = c * g 1
      rw [hspin, Circle.exp_add, hθ]
      change f (Fin.castAdd m (0 : Fin 2)) * (g 1 / g 0) =
        (f (Fin.castAdd m (0 : Fin 2)) / g 0) * g 1
      simp only [div_eq_mul_inv]
      ac_rfl
  have hfirst : circleDiagonal 2 (fun i => f (Fin.castAdd m i)) =
      scaleUnitary 2 (c, memoryWitness .phase) := by
    rw [hg]
    change circleDiagonal 2 (fun i => f (Fin.castAdd m i)) =
      circleDiagonal 2 (fun _ => c) * circleDiagonal 2 g
    rw [← map_mul]
    exact congrArg _ (funext hpair)
  let R : LocalUnitary (2 + m) := indexedBlockUnitary finSumFinEquiv (memoryWitness .rotation, 1)
  refine ⟨J, R, ?_⟩
  have hsmall : MemoryWordSeparation
      (circleDiagonal 2 (fun i => f (Fin.castAdd m i))) (memoryWitness .rotation) := by
    rw [hfirst]
    have he : scaleUnitary 2 (1, memoryWitness .rotation) = memoryWitness .rotation := by
      apply Subtype.ext
      simp [scaleUnitary_val]
    simpa only [he] using memoryWitness_separates_words.scale c 1
  intro w hw z hz
  change (evaluateWord (circleDiagonal (2 + m) f) R w).val = z • 1 at hz
  rw [splitCircleDiagonal] at hz
  have he := indexedBlockWord_scalar_imp_first_scalar finSumFinEquiv
    (circleDiagonal 2 (fun i => f (Fin.castAdd m i)), circleDiagonal m (fun i => f (Fin.natAdd 2 i)))
    (memoryWitness .rotation, 1) w z hz
  exact hsmall w hw z he

end
end PC004582

#print axioms PC004582.memoryWordSeparation_exists

/- A single real function detects when an evaluated memory word is scalar. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary MeasureTheory Matrix Filter Set
open scoped BigOperators

def scalarDefect {I : Type*} [Fintype I] [DecidableEq I] (r : I) (M : Matrix I I ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (M i j - M r r * (1 : Matrix I I ℂ) i j)

theorem scalarDefect_eq_zero_iff {I : Type*} [Fintype I] [DecidableEq I] (r : I) (M : Matrix I I ℂ) :
    scalarDefect r M = 0 ↔ ∃ z : ℂ, M = z • 1 := by
  constructor
  · intro h
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))).mp h
    refine ⟨M r r, ?_⟩
    ext i j
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp
      (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp he)
  · rintro ⟨z, rfl⟩
    simp [scalarDefect, Matrix.smul_apply, smul_eq_mul]

theorem scalarDefect_ne_zero_of_nonscalar {I : Type*} [Fintype I] [DecidableEq I]
    (r : I) (M : Matrix I I ℂ) (h : ∀ z : ℂ, M ≠ z • 1) : scalarDefect r M ≠ 0 :=
  fun he => let ⟨z, hz⟩ := (scalarDefect_eq_zero_iff r M).mp he; h z hz

theorem ae_memoryWordSeparation {P : Type*} [MeasurableSpace P] (μ : Measure P)
    {d : ℕ} (r : Fin d) (K R : P → LocalUnitary d)
    (h : ∀ (w : FreeGroup Bool), w ≠ 1 → ∀ᵐ p ∂μ,
      scalarDefect r (evaluateWord (K p) (R p) w).val ≠ 0) :
    ∀ᵐ p ∂μ, MemoryWordSeparation (K p) (R p) := by
  have hwords : ∀ᵐ p ∂μ, ∀ w : FreeGroup Bool, w ≠ 1 →
      scalarDefect r (evaluateWord (K p) (R p) w).val ≠ 0 := by
    rw [ae_all_iff]
    intro w
    by_cases hw : w = 1
    · exact ae_of_all _ (fun _ hn => (hn hw).elim)
    · exact (h w hw).mono (fun _ hh _ => hh)
  exact hwords.mono fun _ hn w hw z hz => hn w hw ((scalarDefect_eq_zero_iff _ _).mpr ⟨z, hz⟩)

theorem analyticAt_scalarDefect {I : Type*} [Fintype I] [DecidableEq I]
    (r : I) {M : ℝ → Matrix I I ℂ} {t : ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun x => M x i j) t) :
    AnalyticAt ℝ (fun x => scalarDefect r (M x)) t := by
  unfold scalarDefect
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  let F x := M x i j - M x r r * (1 : Matrix I I ℂ) i j
  have hf : AnalyticAt ℝ F t := (h i j).sub ((h r r).mul analyticAt_const)
  have hr : AnalyticAt ℝ (fun x => (F x).re) t := (Complex.reCLM.analyticAt _).comp hf
  have hi : AnalyticAt ℝ (fun x => (F x).im) t := (Complex.imCLM.analyticAt _).comp hf
  exact (hr.mul hr).add (hi.mul hi)

theorem analyticAt_evaluateWord_entry {d : ℕ} {K R : ℝ → LocalUnitary d} {t : ℝ}
    (hK : ∀ i j, AnalyticAt ℝ (fun x => (K x).val i j) t)
    (hR : ∀ i j, AnalyticAt ℝ (fun x => (R x).val i j) t)
    (w : FreeGroup Bool) (i j : Fin d) :
    AnalyticAt ℝ (fun x => (evaluateWord (K x) (R x) w).val i j) t := by
  let letter (a : Bool × Bool) (x : ℝ) : LocalUnitary d :=
    let U := if a.1 then R x else K x
    cond a.2 U U⁻¹
  have hinv {U : ℝ → LocalUnitary d}
      (hU : ∀ i j, AnalyticAt ℝ (fun x => (U x).val i j) t) (a b : Fin d) :
      AnalyticAt ℝ (fun x => ((U x)⁻¹).val a b) t := by
    change AnalyticAt ℝ (fun x => star ((U x).val b a)) t
    exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hU b a)
  have hl (a : Bool × Bool) (i j : Fin d) :
      AnalyticAt ℝ (fun x => (letter a x).val i j) t := by
    obtain ⟨b, s⟩ := a
    cases b <;> cases s
    · exact hinv hK i j
    · exact hK i j
    · exact hinv hR i j
    · exact hR i j
  have hp (l : List (Bool × Bool)) (i j : Fin d) :
      AnalyticAt ℝ (fun x => ((l.map fun a => letter a x).prod).val i j) t := by
    induction l generalizing i j with
    | nil => exact analyticAt_const
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons]
      change AnalyticAt ℝ (fun x => ((letter a x).val * ((rest.map fun a => letter a x).prod).val) i j) t
      simp only [Matrix.mul_apply]
      exact Finset.analyticAt_fun_sum _ fun k _ => (hl a i k).mul (ih k j)
  have he (x : ℝ) : evaluateWord (K x) (R x) w = (w.toWord.map fun a => letter a x).prod := by
    change FreeGroup.lift (fun b => if b then R x else K x) w = _
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk]
  simpa only [he] using hp w.toWord i j

end
end PC004582

#print axioms PC004582.scalarDefect_eq_zero_iff
#print axioms PC004582.ae_memoryWordSeparation
#print axioms PC004582.analyticAt_scalarDefect
#print axioms PC004582.analyticAt_evaluateWord_entry

/- At a fixed rotation witness, the exceptional phase parameters form a null set. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary MeasureTheory Matrix Set

theorem analyticAt_memoryPhase_entry {d : ℕ} (i j : Fin d) (t : ℝ) :
    AnalyticAt ℝ (fun J : ℝ => (memoryPhase d J).val i j) t := by
  by_cases h : i = j
  · subst j
    simp only [memoryPhase, circleDiagonal, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.diagonal_apply_eq, Circle.coe_exp]
    have hr : AnalyticAt ℝ (fun x : ℝ => x * (spinWeight i / 2)) t :=
      analyticAt_id.mul analyticAt_const
    have ha : AnalyticAt ℝ (fun x : ℝ => (↑(x * (spinWeight i / 2)) : ℂ) * Complex.I) t :=
      ((Complex.ofRealCLM.analyticAt _).comp hr).mul analyticAt_const
    have hex (z : ℂ) : AnalyticAt ℝ Complex.exp z := (analyticAt_cexp (z := z)).restrictScalars
    simpa only [Function.comp_def, mul_div_assoc] using (hex _).comp ha
  · simpa [memoryPhase, circleDiagonal, Matrix.diagonal_apply_ne _ h] using
      (analyticAt_const (𝕜 := ℝ) (v := (0 : ℂ)) (x := t))

theorem ae_memoryPhase_separates_at_one_rotation {d : ℕ} (r : Fin d) (J₀ : ℝ)
    (R : LocalUnitary d) (h : MemoryWordSeparation (memoryPhase d J₀) R) :
    ∀ᵐ J ∂volume, MemoryWordSeparation (memoryPhase d J) R := by
  apply ae_memoryWordSeparation volume r (memoryPhase d) (fun _ => R)
  intro w hw
  apply ae_analytic_real_ne_zero
  · intro t _
    exact analyticAt_scalarDefect r (analyticAt_evaluateWord_entry
      (fun i j => analyticAt_memoryPhase_entry i j t)
      (fun _ _ => analyticAt_const) w)
  · exact ⟨J₀, scalarDefect_ne_zero_of_nonscalar _ _ (h w hw)⟩

theorem exists_rotation_ae_memoryWordSeparation {d : ℕ} (hd : 2 ≤ d) :
    ∃ R : LocalUnitary d, ∀ᵐ J ∂volume, MemoryWordSeparation (memoryPhase d J) R := by
  obtain ⟨J, R, h⟩ := memoryWordSeparation_exists hd
  exact ⟨R, ae_memoryPhase_separates_at_one_rotation ⟨0, by omega⟩ J R h⟩

end
end PC004582

#print axioms PC004582.ae_memoryPhase_separates_at_one_rotation
#print axioms PC004582.exists_rotation_ae_memoryWordSeparation

/- Every finite-dimensional unitary is reached by an analytic one-parameter subgroup. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix Set Complex
open scoped Matrix.Norms.L2Operator

private abbrev MemoryMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

-- The proof of Mathlib's Unitary.expUnitary_argSelfAdjoint needs only continuity
-- of the argument on the particular spectrum. A matrix has finite spectrum.
theorem expUnitary_arg_of_matrix (d : ℕ) (U : LocalUnitary d) :
    selfAdjoint.expUnitary (Unitary.argSelfAdjoint U) = U := by
  apply Subtype.ext
  have hc : ContinuousOn Complex.arg (spectrum ℂ (U.val)) := U.val.finite_spectrum.continuousOn _
  rw [selfAdjoint.expUnitary_coe, Unitary.argSelfAdjoint_coe,
    ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ (U.val)]
  congr! 1 with z hz
  have hn := spectrum.norm_eq_one_of_unitary U.property hz
  let u : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hn⟩
  have he := congrArg (fun x : Circle => (x : ℂ)) (Circle.exp_arg u)
  simpa [Function.comp_def, smul_eq_mul, ← Complex.exp_eq_exp_ℂ, Circle.coe_exp, mul_comm, u] using he

def matrixUnitaryOrbit {d : ℕ} (H : selfAdjoint (MemoryMatrix d)) (t : ℝ) : LocalUnitary d :=
  selfAdjoint.expUnitary (t • H)

theorem continuous_matrixUnitaryOrbit {d : ℕ} (H : selfAdjoint (MemoryMatrix d)) :
    Continuous (matrixUnitaryOrbit H) := by
  let _ : NormedAlgebra ℝ (MemoryMatrix d) := NormedAlgebra.restrictScalars ℝ ℂ _
  apply selfAdjoint.continuous_expUnitary.comp
  apply continuous_induced_rng.mpr
  change Continuous (fun t : ℝ => t • (H : MemoryMatrix d))
  exact continuous_id.smul continuous_const

theorem matrixUnitaryOrbit_zero {d : ℕ} (H : selfAdjoint (MemoryMatrix d)) :
    matrixUnitaryOrbit H 0 = 1 := by
  simp [matrixUnitaryOrbit]

theorem matrixUnitaryOrbit_add {d : ℕ} (H : selfAdjoint (MemoryMatrix d)) (s t : ℝ) :
    matrixUnitaryOrbit H (s + t) = matrixUnitaryOrbit H s * matrixUnitaryOrbit H t := by
  unfold matrixUnitaryOrbit
  rw [add_smul]
  apply Commute.expUnitary_add
  change Commute (s • (H : MemoryMatrix d)) (t • (H : MemoryMatrix d))
  exact ((Commute.refl (H : MemoryMatrix d)).smul_left s).smul_right t

private def matrixEntryLinear {d : ℕ} (i j : Fin d) : MemoryMatrix d →L[ℝ] ℂ :=
  (show MemoryMatrix d →ₗ[ℝ] ℂ from
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

private theorem matrixEntryLinear_apply {d : ℕ} (i j : Fin d) (M : MemoryMatrix d) :
    matrixEntryLinear i j M = M i j := rfl

theorem analyticAt_matrixUnitaryOrbit_mul_entry {d : ℕ} (H : selfAdjoint (MemoryMatrix d))
    (U : LocalUnitary d) (i j : Fin d) (t : ℝ) :
    AnalyticAt ℝ (fun x => (matrixUnitaryOrbit H x * U).val i j) t := by
  let _ : NormedAlgebra ℝ (MemoryMatrix d) := NormedAlgebra.restrictScalars ℝ ℂ _
  let Z : MemoryMatrix d := Complex.I • (H : MemoryMatrix d)
  let L : ℝ →L[ℝ] MemoryMatrix d := (LinearMap.toSpanSingleton ℝ (MemoryMatrix d) Z).toContinuousLinearMap
  have ha : AnalyticAt ℝ (fun x : ℝ => x • Z) t := by
    change AnalyticAt ℝ L t
    exact L.analyticAt t
  have he : AnalyticAt ℝ (fun x : ℝ => NormedSpace.exp (x • Z)) t :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (t • Z)).comp (f := fun x : ℝ => x • Z) ha
  have hv : AnalyticAt ℝ (fun x => NormedSpace.exp (x • Z) * U.val) t := he.mul analyticAt_const
  have hc := ((matrixEntryLinear i j).analyticAt _).comp hv
  have hcoe (x : ℝ) : (matrixUnitaryOrbit H x).val = NormedSpace.exp (x • Z) := by
    change NormedSpace.exp (Complex.I • (x • (H : MemoryMatrix d))) = _
    rw [smul_comm]
  simpa only [Function.comp_def, matrixEntryLinear_apply, Submonoid.coe_mul, hcoe] using hc

theorem unitary_analyticOrbitSteps_eq_univ {d : ℕ} (f : LocalUnitary d → ℝ)
    (hf : ∀ (a : ℝ → LocalUnitary d) (t : ℝ),
      (∀ i j, AnalyticAt ℝ (fun x => (a x).val i j) t) →
        AnalyticAt ℝ (fun x => f (a x)) t) :
    AnalyticOrbitSteps f = univ := by
  apply Set.eq_univ_of_forall
  intro U
  let H := Unitary.argSelfAdjoint U
  refine ⟨matrixUnitaryOrbit H, continuous_matrixUnitaryOrbit H, matrixUnitaryOrbit_zero H,
    matrixUnitaryOrbit_add H, ?_, ?_⟩
  · intro V t _
    exact hf _ _ (fun i j => analyticAt_matrixUnitaryOrbit_mul_entry H V i j t)
  · simpa [H, matrixUnitaryOrbit] using expUnitary_arg_of_matrix d U

end
end PC004582

#print axioms PC004582.expUnitary_arg_of_matrix
#print axioms PC004582.unitary_analyticOrbitSteps_eq_univ

/- Separation of the memory words for the product of Haar and phase measures. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix MeasureTheory Set

instance localHaar_isHaarMeasure (d : ℕ) : (localHaar d).IsHaarMeasure := by
  unfold localHaar
  infer_instance

instance localUnitary_secondCountable (d : ℕ) : SecondCountableTopology (LocalUnitary d) := by
  let _ : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

instance localUnitary_measurableMul (d : ℕ) : MeasurableMul₂ (LocalUnitary d) :=
  ⟨continuous_mul.measurable⟩

instance localUnitary_measurableInv (d : ℕ) : MeasurableInv (LocalUnitary d) :=
  ⟨continuous_inv.measurable⟩

theorem continuous_evaluateWord {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] {K R : X → G}
    (hK : Continuous K) (hR : Continuous R) (w : FreeGroup Bool) :
    Continuous (fun x => evaluateWord (K x) (R x) w) := by
  let letter (a : Bool × Bool) (x : X) :=
    let U := if a.1 then R x else K x
    cond a.2 U U⁻¹
  have hl (a : Bool × Bool) : Continuous (letter a) := by
    obtain ⟨b, s⟩ := a
    cases b <;> cases s
    · exact hK.inv
    · exact hK
    · exact hR.inv
    · exact hR
  have hp (l : List (Bool × Bool)) : Continuous (fun x => (l.map fun a => letter a x).prod) := by
    induction l with
    | nil => exact continuous_const
    | cons a rest ih => exact (hl a).mul ih
  have he (x : X) : evaluateWord (K x) (R x) w = (w.toWord.map fun a => letter a x).prod := by
    change FreeGroup.lift (fun b => if b then R x else K x) w = _
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk]
  simpa only [he] using hp w.toWord

theorem continuous_scalarDefect {I : Type*} [Fintype I] [DecidableEq I] (r : I) :
    Continuous (scalarDefect r) := by
  unfold scalarDefect
  fun_prop

theorem continuous_memoryPhase (d : ℕ) : Continuous (memoryPhase d) := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  exact continuous_iff_continuousAt.mpr (fun t => (analyticAt_memoryPhase_entry i j t).continuousAt)

theorem haar_ae_ne_zero_of_entry_analytic {d : ℕ} (f : LocalUnitary d → ℝ)
    (hcont : Continuous f) (hn : ∃ U, f U ≠ 0)
    (hentry : ∀ (a : ℝ → LocalUnitary d) (t : ℝ),
      (∀ i j, AnalyticAt ℝ (fun x => (a x).val i j) t) →
        AnalyticAt ℝ (fun x => f (a x)) t) :
    ∀ᵐ U ∂localHaar d, f U ≠ 0 := by
  refine haar_ae_ne_zero_of_analytic_steps (localHaar d) f hcont hn ?_
  rw [unitary_analyticOrbitSteps_eq_univ f hentry, Subgroup.closure_univ]

theorem haar_ae_memoryWordDefect_ne_zero {d : ℕ} (r : Fin d) (K : LocalUnitary d)
    (w : FreeGroup Bool) (hn : ∃ V, scalarDefect r (evaluateWord K V w).val ≠ 0) :
    ∀ᵐ V ∂localHaar d, scalarDefect r (evaluateWord K V w).val ≠ 0 := by
  refine haar_ae_ne_zero_of_entry_analytic _ ?_ hn ?_
  · exact (continuous_scalarDefect r).comp
      (continuous_subtype_val.comp
        (continuous_evaluateWord (G := LocalUnitary d) (X := LocalUnitary d)
          continuous_const continuous_id w))
  · intro a t ha
    exact analyticAt_scalarDefect r (analyticAt_evaluateWord_entry (fun _ _ => analyticAt_const) ha w)

theorem ae_memoryWordSeparation_haar_prod {d : ℕ} (hd : 2 ≤ d) (s : Set ℝ) :
    ∀ᵐ p ∂(localHaar d).prod (volume.restrict s),
      MemoryWordSeparation (memoryPhase d p.2) p.1 := by
  let r : Fin d := ⟨0, by omega⟩
  obtain ⟨V₀, hV₀⟩ := exists_rotation_ae_memoryWordSeparation hd
  apply ae_memoryWordSeparation ((localHaar d).prod (volume.restrict s)) r
    (fun p => memoryPhase d p.2) Prod.fst
  intro w hw
  let f (p : LocalUnitary d × ℝ) := scalarDefect r (evaluateWord (memoryPhase d p.2) p.1 w).val
  have hcont : Continuous f :=
    (continuous_scalarDefect r).comp (continuous_subtype_val.comp
      (continuous_evaluateWord ((continuous_memoryPhase d).comp continuous_snd) continuous_fst w))
  have hm : MeasurableSet {p | f p ≠ 0} := (isClosed_eq hcont continuous_const).isOpen_compl.measurableSet
  change ∀ᵐ p ∂(localHaar d).prod (volume.restrict s), f p ≠ 0
  rw [Measure.ae_prod_iff_ae_ae hm, Measure.ae_ae_comm hm]
  refine (ae_restrict_of_ae hV₀).mono fun J hJ => ?_
  exact haar_ae_memoryWordDefect_ne_zero r (memoryPhase d J) w
    ⟨V₀, scalarDefect_ne_zero_of_nonscalar _ _ (hJ w hw)⟩

end
end PC004582

#print axioms PC004582.haar_ae_memoryWordDefect_ne_zero
#print axioms PC004582.ae_memoryWordSeparation_haar_prod

/- The effective rotations have the registered Haar law. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary MeasureTheory Matrix Complex Set

private def conjugateLocalHom (d : ℕ) : LocalUnitary d →* LocalUnitary d where
  toFun := conjugateLocal
  map_one' := Subtype.ext ((starRingEnd ℂ).mapMatrix.map_one)
  map_mul' A B := Subtype.ext ((starRingEnd ℂ).mapMatrix.map_mul A.val B.val)

theorem measurePreserving_conjugateLocal (d : ℕ) :
    MeasurePreserving (conjugateLocal (d := d)) (localHaar d) (localHaar d) := by
  change MeasurePreserving (conjugateLocalHom d) _ _
  refine MonoidHom.measurePreserving ?_ ?_ rfl
  · apply continuous_induced_rng.mpr
    apply continuous_matrix
    intro i j
    change Continuous (fun U : LocalUnitary d => conj (U.val i j))
    exact continuous_star.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  · intro U
    refine ⟨conjugateLocal U, Subtype.ext ?_⟩
    ext i j
    change conj (conj (U.val i j)) = U.val i j
    simp

private theorem eq_localHaar_of_leftInvariant (d : ℕ) (μ : Measure (LocalUnitary d))
    [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] : μ = localHaar d := by
  symm
  unfold localHaar
  exact (Measure.haarMeasure_eq_iff _ μ).mpr measure_univ

private instance localHaar_isMulRightInvariant (d : ℕ) : (localHaar d).IsMulRightInvariant := by
  constructor
  intro U
  let ν := (localHaar d).map (· * U)
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_mul_const U).aemeasurable).mpr inferInstance
  exact eq_localHaar_of_leftInvariant d ν

private instance localHaar_isInvInvariant (d : ℕ) : (localHaar d).IsInvInvariant := by
  haveI : IsProbabilityMeasure (localHaar d).inv :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_inv : Measurable (Inv.inv : LocalUnitary d → LocalUnitary d)).aemeasurable).mpr inferInstance
  exact ⟨eq_localHaar_of_leftInvariant d (localHaar d).inv⟩

theorem measurePreserving_localTranspose (d : ℕ) :
    MeasurePreserving (UnitaryGroup.transpose (n := Fin d) (α := ℂ)) (localHaar d) (localHaar d) := by
  have h := (Measure.measurePreserving_inv (localHaar d)).comp (measurePreserving_conjugateLocal d)
  change MeasurePreserving (fun U : LocalUnitary d => (UnitaryGroup.map_star U)⁻¹) _ _ at h
  simpa only [UnitaryGroup.map_star_inv_eq_transpose] using h

private theorem measurePreserving_prodMap {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {μa : Measure A} {μb : Measure B} {μc : Measure C} {μd : Measure D} [SFinite μc]
    {f : A → B} {g : C → D} (hf : MeasurePreserving f μa μb) (hg : MeasurePreserving g μc μd) :
    MeasurePreserving (Prod.map f g) (μa.prod μc) (μb.prod μd) := by
  refine ⟨hf.measurable.prodMap hg.measurable, ?_⟩
  rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable, hf.map_eq, hg.map_eq]

private theorem measurePreserving_of_sections {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure B} {ρ : Measure C} [IsProbabilityMeasure μ] [SFinite ν]
    {f : A × B → C} (hf : Measurable f)
    (hsection : ∀ a, MeasurePreserving (fun b => f (a, b)) ν ρ) :
    MeasurePreserving f (μ.prod ν) ρ := by
  refine ⟨hf, ?_⟩
  ext s hs
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
  have h (a : A) : ν (Prod.mk a ⁻¹' (f ⁻¹' s)) = ρ s :=
    (hsection a).measure_preimage hs.nullMeasurableSet
  simp only [h, lintegral_const, measure_univ, mul_one]

private def localPairHaar (d : ℕ) : Measure (LocalUnitary d × LocalUnitary d) :=
  (localHaar d).prod (localHaar d)

private instance (d : ℕ) : IsProbabilityMeasure (localPairHaar d) := by
  unfold localPairHaar
  infer_instance

def fullParameterMeasure (d : ℕ) : Measure (GateParameters d) :=
  ((localPairHaar d).prod (localPairHaar d)).prod volume

theorem parameterMeasure_le_full (d : ℕ) : parameterMeasure d ≤ fullParameterMeasure d :=
  Measure.prod_mono le_rfl Measure.restrict_le_self

theorem measurePreserving_memoryRotation (d : ℕ) :
    MeasurePreserving
      (fun p : (LocalUnitary d × LocalUnitary d) × (LocalUnitary d × LocalUnitary d) =>
        UnitaryGroup.transpose p.1.2 * UnitaryGroup.transpose p.2.1)
      ((localPairHaar d).prod (localPairHaar d)) (localHaar d) := by
  have hT := measurePreserving_localTranspose d
  refine measurePreserving_of_sections ?_ fun a => ?_
  · exact (hT.measurable.comp (measurable_snd.comp measurable_fst)).mul
      (hT.measurable.comp (measurable_fst.comp measurable_snd))
  · exact (measurePreserving_mul_left (localHaar d) (UnitaryGroup.transpose a.2)).comp
      (hT.comp (measurePreserving_fst (μ := localHaar d) (ν := localHaar d)))

theorem measurePreserving_echoRotation (d : ℕ) :
    MeasurePreserving
      (fun p : (LocalUnitary d × LocalUnitary d) × (LocalUnitary d × LocalUnitary d) =>
        UnitaryGroup.transpose p.1.1 * UnitaryGroup.transpose p.2.2)
      ((localPairHaar d).prod (localPairHaar d)) (localHaar d) := by
  have hT := measurePreserving_localTranspose d
  refine measurePreserving_of_sections ?_ fun a => ?_
  · exact (hT.measurable.comp (measurable_fst.comp measurable_fst)).mul
      (hT.measurable.comp (measurable_snd.comp measurable_snd))
  · exact (measurePreserving_mul_left (localHaar d) (UnitaryGroup.transpose a.1)).comp
      (hT.comp (measurePreserving_snd (μ := localHaar d) (ν := localHaar d)))

theorem ae_wordSeparation_fullParameters {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ p ∂fullParameterMeasure d,
      MemoryWordSeparation (memoryPhase d p.2) (memoryB p * memoryC p) := by
  have hP := measurePreserving_prodMap (measurePreserving_memoryRotation d)
    (MeasurePreserving.id (volume : Measure ℝ))
  have h := ae_memoryWordSeparation_haar_prod hd (univ : Set ℝ)
  rw [Measure.restrict_univ] at h
  exact hP.quasiMeasurePreserving.ae h

theorem ae_wordSeparation_parameters {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ p ∂parameterMeasure d,
      MemoryWordSeparation (memoryPhase d p.2) (memoryB p * memoryC p) :=
  (ae_wordSeparation_fullParameters hd).filter_mono (ae_mono (parameterMeasure_le_full d))

theorem measurePreserving_reflectFullParameters (d : ℕ) :
    MeasurePreserving (reflectParameters (d := d)) (fullParameterMeasure d) (fullParameterMeasure d) := by
  let hC := measurePreserving_conjugateLocal d
  have hPair := (measurePreserving_prodMap hC hC).comp
    (Measure.measurePreserving_swap (μ := localHaar d) (ν := localHaar d))
  exact measurePreserving_prodMap (measurePreserving_prodMap hPair hPair)
    (Measure.measurePreserving_neg (volume : Measure ℝ))

end
end PC004582

#print axioms PC004582.ae_wordSeparation_fullParameters
#print axioms PC004582.measurePreserving_echoRotation
#print axioms PC004582.measurePreserving_reflectFullParameters

/- The registered conclusion follows from a single-pair commutant criterion. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix MeasureTheory

def LocalCommutantExpansion {d : ℕ} (Q : LocalUnitary d) : Prop :=
  ∀ (x : ℕ) (X : Operators (PairLabels d x)),
    (∀ i : Fin x, Commute X (localPairOperator i (pairDifference d)) ∧
      Commute X (localPairOperator i (sandwich (pairRotation Q) (pairDifference d)))) →
    ∃ c : Finset (Fin x) → ℂ, X = ∑ S, c S • pairingProduct S

private theorem echoRotation_injective {d x : ℕ} (p : GateParameters d) :
    Function.Injective (echoRotation (x := x) p) := by
  let U : Matrix.unitaryGroup (PairLabels d x) ℂ :=
    ⟨pairPre p * pairPost p, mul_mem (pairedRotation_unitary _) (pairedRotation_unitary _)⟩
  exact (unitarySandwich U).injective

theorem row_hasOnlyPairingEigenvectors_of_commutant {d x : ℕ} (hd : 2 ≤ d) (p : GateParameters d)
    (hwords : MemoryWordSeparation (memoryPhase d p.2) (memoryB p * memoryC p))
    (hQ : LocalCommutantExpansion (echoLocalRotation p)) :
    hasOnlyPairingEigenvectors (transferMatrix (x := x) .row (familyGate p)) := by
  refine row_hasOnlyPairingEigenvectors_of_echo hd p
    (norm_pairOverlap_lt_one_of_word_separation (by omega) p hwords) ?_
  intro X z hs he
  by_cases hz : z = 0
  · have hx : X = 0 := echoRotation_injective p (by rw [he, hz, zero_smul, map_zero])
    exact ⟨fun _ => 0, by simp [hx]⟩
  · exact hQ x X (fun i => echo_eigen_commute_local_differences p X hz hs he i)

theorem peripheral_eigenvectors_ae_of_commutant (d : ℕ) (hd : 2 ≤ d)
    (hcomm : ∀ᵐ Q ∂localHaar d, LocalCommutantExpansion Q) :
    ∀ᵐ p ∂parameterMeasure d, ∀ (x : ℕ), 1 ≤ x →
      hasOnlyPairingEigenvectors (transferMatrix (x := x) .row (familyGate p)) ∧
      hasOnlyPairingEigenvectors (transferMatrix (x := x) .column (familyGate p)) := by
  have hQ : ∀ᵐ p ∂fullParameterMeasure d, LocalCommutantExpansion (echoLocalRotation p) :=
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae
      ((measurePreserving_echoRotation d).quasiMeasurePreserving.ae hcomm)
  have hrow : ∀ᵐ p ∂fullParameterMeasure d, ∀ x : ℕ, 1 ≤ x →
      hasOnlyPairingEigenvectors (transferMatrix (x := x) .row (familyGate p)) :=
    ((ae_wordSeparation_fullParameters hd).and hQ).mono fun p ⟨hw, hc⟩ _ _ =>
      row_hasOnlyPairingEigenvectors_of_commutant hd p hw hc
  have hcol := (measurePreserving_reflectFullParameters d).quasiMeasurePreserving.ae hrow
  refine ((hrow.and hcol).mono fun p ⟨hr, hc⟩ x hx => ⟨hr x hx, ?_⟩).filter_mono
    (ae_mono (parameterMeasure_le_full d))
  rw [column_transfer_eq_row_reflect, reflectGate_familyGate]
  exact hc x hx

end
end PC004582

#print axioms PC004582.peripheral_eigenvectors_ae_of_commutant

/- The mirror-pair action is the infinitesimal action by matrix conjugation. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix Complex
open scoped Matrix Kronecker ComplexConjugate

private def pairLeft (d : ℕ) : Operators (Fin d) →ₗ[ℂ] Operators (Wire d) where
  toFun A := A ⊗ₖ (1 : Operators (Fin d))
  map_add' A B := Matrix.add_kronecker A B _
  map_smul' z A := Matrix.smul_kronecker z A _

private def pairRight (d : ℕ) : Operators (Fin d) →ₗ[ℂ] Operators (Wire d) where
  toFun A := (1 : Operators (Fin d)) ⊗ₖ Aᵀ
  map_add' A B := by rw [Matrix.transpose_add, Matrix.kronecker_add]
  map_smul' z A := by rw [Matrix.transpose_smul, Matrix.kronecker_smul, RingHom.id_apply]

def pairLieAction (d : ℕ) : Operators (Fin d) →ₗ[ℂ] Operators (Wire d) :=
  pairLeft d - pairRight d

private theorem pairLeft_mul {d : ℕ} (A B : Operators (Fin d)) :
    pairLeft d A * pairLeft d B = pairLeft d (A * B) := by
  change (A ⊗ₖ (1 : Operators (Fin d))) * (B ⊗ₖ (1 : Operators (Fin d))) = _
  rw [← mul_kronecker_mul, mul_one]
  rfl

private theorem pairRight_mul {d : ℕ} (A B : Operators (Fin d)) :
    pairRight d A * pairRight d B = pairRight d (B * A) := by
  change ((1 : Operators (Fin d)) ⊗ₖ Aᵀ) * ((1 : Operators (Fin d)) ⊗ₖ Bᵀ) =
    (1 : Operators (Fin d)) ⊗ₖ (B * A)ᵀ
  rw [← mul_kronecker_mul, mul_one, Matrix.transpose_mul]

private theorem pairLeft_right_commute {d : ℕ} (A B : Operators (Fin d)) :
    Commute (pairLeft d A) (pairRight d B) := by
  show (A ⊗ₖ (1 : Operators (Fin d))) * ((1 : Operators (Fin d)) ⊗ₖ Bᵀ) =
    ((1 : Operators (Fin d)) ⊗ₖ Bᵀ) * (A ⊗ₖ (1 : Operators (Fin d)))
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]

theorem pairLieAction_commutator {d : ℕ} (A B : Operators (Fin d)) :
    pairLieAction d (A * B - B * A) =
      pairLieAction d A * pairLieAction d B - pairLieAction d B * pairLieAction d A := by
  change pairLeft d (A * B - B * A) - pairRight d (A * B - B * A) =
    (pairLeft d A - pairRight d A) * (pairLeft d B - pairRight d B) -
      (pairLeft d B - pairRight d B) * (pairLeft d A - pairRight d A)
  simp only [map_sub, ← pairLeft_mul, ← pairRight_mul, sub_mul, mul_sub,
    (pairLeft_right_commute A B).eq, (pairLeft_right_commute B A).eq]
  abel

def pairSpin (d : ℕ) : Operators (Fin d) := Matrix.diagonal fun i => (i.val : ℂ)

theorem pairLieAction_spin (d : ℕ) : pairLieAction d (pairSpin d) = pairDifference d := by
  ext a b
  rcases a with ⟨i, j⟩
  rcases b with ⟨k, l⟩
  change (pairSpin d ⊗ₖ (1 : Operators (Fin d)) - (1 : Operators (Fin d)) ⊗ₖ (pairSpin d)ᵀ)
    (i, j) (k, l) = pairDifference d (i, j) (k, l)
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [pairSpin, pairDifference, difference, Matrix.diagonal_apply, Matrix.one_apply, hi, hj,
      Int.cast_sub]

theorem pairSpin_commutator_entry {d : ℕ} (A : Operators (Fin d)) (i j : Fin d) :
    (pairSpin d * A - A * pairSpin d) i j = ((i.val : ℂ) - j.val) * A i j := by
  unfold pairSpin
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem pairLieAction_mulVec {d : ℕ} (A B : Operators (Fin d)) :
    (pairLieAction d A).mulVec (fun x : Wire d => B x.1 x.2) =
      fun x : Wire d => (A * B - B * A) x.1 x.2 := by
  classical
  funext x
  rcases x with ⟨i, j⟩
  change (∑ y : Wire d,
    (A i y.1 * (1 : Operators (Fin d)) j y.2 -
      (1 : Operators (Fin d)) i y.1 * A y.2 j) * B y.1 y.2) = _
  rw [Fintype.sum_prod_type]
  simp only [sub_mul, Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.mul_apply]
  have hleft (k : Fin d) :
      (∑ l : Fin d, (A i k * (1 : Operators (Fin d)) j l) * B k l) = A i k * B k j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]
    · simp
  have hright (l : Fin d) :
      (∑ k : Fin d, ((1 : Operators (Fin d)) i k * A l j) * B k l) = B i l * A l j := by
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro a _ ha
      rw [Matrix.one_apply_ne (Ne.symm ha), zero_mul, zero_mul]
    · simp
  simp only [hleft]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => hright k)

theorem pairLieAction_sandwich {d : ℕ} (U : LocalUnitary d) (A : Operators (Fin d)) :
    sandwich (pairRotation U) (pairLieAction d A) = pairLieAction d (sandwich U.val A) := by
  let V : Operators (Fin d) := U.val.map conj
  have hv : Vᴴ = U.valᵀ := by
    ext i j
    change conj (conj (U.val j i)) = U.val j i
    simp
  have hU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (conjugateLocal U).property
  have ht : (U.val * A * U.valᴴ)ᵀ = V * Aᵀ * Vᴴ := by
    have hT : (U.valᴴ)ᵀ = V := by ext i j; rfl
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hT, hv, mul_assoc]
  change (U.val ⊗ₖ V) *
      (A ⊗ₖ (1 : Operators (Fin d)) - (1 : Operators (Fin d)) ⊗ₖ Aᵀ) *
      (U.val ⊗ₖ V)ᴴ =
    (U.val * A * U.valᴴ) ⊗ₖ (1 : Operators (Fin d)) -
      (1 : Operators (Fin d)) ⊗ₖ (U.val * A * U.valᴴ)ᵀ
  simp only [mul_sub, sub_mul, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    mul_one, hU, hV, ht]

private theorem localPairOperator_entry {d x : ℕ} (i : Fin x) (A : Operators (Wire d))
    (a b : PairLabels d x) :
    localPairOperator i A a b = A (a i) (b i) *
      ∏ j ∈ Finset.univ.erase i, (1 : Operators (Wire d)) (a j) (b j) := by
  classical
  unfold localPairOperator productMatrix
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [ite_true]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hj)]

def localPairLinear {d x : ℕ} (i : Fin x) : Operators (Wire d) →ₗ[ℂ] Operators (PairLabels d x) where
  toFun := localPairOperator i
  map_add' A B := by
    ext a b
    simp only [localPairOperator_entry, Matrix.add_apply, add_mul]
  map_smul' z A := by
    ext a b
    simp only [localPairOperator_entry, Matrix.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]

theorem localPairOperator_mul {d x : ℕ} (i : Fin x) (A B : Operators (Wire d)) :
    localPairOperator i (A * B) = localPairOperator i A * localPairOperator i B := by
  classical
  unfold localPairOperator
  rw [productMatrix_mul]
  apply congrArg productMatrix
  funext j
  by_cases h : j = i <;> simp [h]

def actedPair {d x : ℕ} (i : Fin x) : Operators (Fin d) →ₗ[ℂ] Operators (PairLabels d x) :=
  (localPairLinear i).comp (pairLieAction d)

theorem actedPair_commutator {d x : ℕ} (i : Fin x) (A B : Operators (Fin d)) :
    actedPair i (A * B - B * A) = actedPair i A * actedPair i B - actedPair i B * actedPair i A := by
  unfold actedPair
  rw [LinearMap.comp_apply, pairLieAction_commutator, map_sub]
  exact congrArg₂ Sub.sub (localPairOperator_mul i _ _) (localPairOperator_mul i _ _)

def localActionCentralizer {d x : ℕ} (i : Fin x) (X : Operators (PairLabels d x)) :
    Submodule ℂ (Operators (Fin d)) where
  carrier := {A | Commute X (actedPair i A)}
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact Commute.zero_right X
  add_mem' := by
    intro A B hA hB
    change Commute X (actedPair i (A + B))
    rw [map_add]
    exact Commute.add_right hA hB
  smul_mem' := by
    intro z A hA
    change Commute X (actedPair i (z • A))
    rw [map_smul]
    exact Commute.smul_right hA z

theorem localActionCentralizer_commutator {d x : ℕ} (i : Fin x) (X : Operators (PairLabels d x))
    {A B : Operators (Fin d)} (hA : A ∈ localActionCentralizer i X) (hB : B ∈ localActionCentralizer i X) :
    A * B - B * A ∈ localActionCentralizer i X := by
  change Commute X (actedPair i (A * B - B * A))
  rw [actedPair_commutator]
  exact (Commute.mul_right hA hB).sub_right (Commute.mul_right hB hA)

theorem localActionCentralizer_mem_spin {d x : ℕ} (i : Fin x) (X : Operators (PairLabels d x))
    (h : Commute X (localPairOperator i (pairDifference d))) :
    pairSpin d ∈ localActionCentralizer i X := by
  change Commute X (localPairOperator i (pairLieAction d (pairSpin d)))
  rwa [pairLieAction_spin]

theorem localActionCentralizer_mem_rotated_spin {d x : ℕ} (i : Fin x) (X : Operators (PairLabels d x))
    (U : LocalUnitary d) (h : Commute X (localPairOperator i (sandwich (pairRotation U) (pairDifference d)))) :
    sandwich U.val (pairSpin d) ∈ localActionCentralizer i X := by
  change Commute X (localPairOperator i (pairLieAction d (sandwich U.val (pairSpin d))))
  rwa [← pairLieAction_sandwich, pairLieAction_spin]

end
end PC004582

#print axioms PC004582.pairLieAction_commutator
#print axioms PC004582.pairLieAction_sandwich
#print axioms PC004582.pairLieAction_mulVec
#print axioms PC004582.localActionCentralizer_commutator
#print axioms PC004582.localActionCentralizer_mem_rotated_spin

/- Polynomial interpolation under commutation with a diagonal matrix. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped BigOperators Matrix

def LieClosedMatrices {I : Type*} [Fintype I] (S : Submodule ℂ (Operators I)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A * B - B * A ∈ S

def diagonalGapPart {I : Type*} (D : I → ℂ) (z : ℂ) (A : Operators I) : Operators I :=
  fun i j => if D i - D j = z then A i j else 0

theorem diagonalGapPart_mem {I : Type*} [Fintype I] [DecidableEq I]
    (S : Submodule ℂ (Operators I)) (hs : LieClosedMatrices S)
    (D : I → ℂ) (hD : Matrix.diagonal D ∈ S) (z : ℂ) {A : Operators I} (hA : A ∈ S) :
    diagonalGapPart D z A ∈ S := by
  classical
  let step (w : ℂ) (M : Operators I) :=
    (z - w)⁻¹ • (Matrix.diagonal D * M - M * Matrix.diagonal D - w • M)
  have hstep (w : ℂ) (M : Operators I) (hM : M ∈ S) : step w M ∈ S :=
    S.smul_mem _ (S.sub_mem (hs _ hD _ hM) (S.smul_mem _ hM))
  have hentry (w : ℂ) (M : Operators I) (i j : I) :
      step w M i j = ((z - w)⁻¹ * (D i - D j - w)) * M i j := by
    simp only [step, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      smul_eq_mul]
    ring
  have hpoly (T : Finset ℂ) :
      ∃ M ∈ S, ∀ i j, M i j = (∏ w ∈ T, (z - w)⁻¹ * (D i - D j - w)) * A i j := by
    induction T using Finset.induction_on with
    | empty => exact ⟨A, hA, by simp⟩
    | insert w T hw ih =>
      obtain ⟨M, hM, he⟩ := ih
      refine ⟨step w M, hstep w M hM, fun i j => ?_⟩
      simp only [hentry, he, Finset.prod_insert hw, mul_assoc]
  let G := Finset.univ.image (fun p : I × I => D p.1 - D p.2)
  obtain ⟨M, hM, he⟩ := hpoly (G.erase z)
  have hM' : M = diagonalGapPart D z A := by
    ext i j
    rw [he]
    by_cases hij : D i - D j = z
    · have hprod : (∏ w ∈ G.erase z, (z - w)⁻¹ * (D i - D j - w)) = 1 := by
        apply Finset.prod_eq_one
        intro w hw
        rw [hij]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hw)))
      rw [hprod, one_mul]
      simp [diagonalGapPart, hij]
    · have hg : D i - D j ∈ G.erase z :=
        Finset.mem_erase.mpr ⟨hij, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩
      have hprod : (∏ w ∈ G.erase z, (z - w)⁻¹ * (D i - D j - w)) = 0 :=
        Finset.prod_eq_zero hg (by simp)
      rw [hprod, zero_mul]
      simp [diagonalGapPart, hij]
  exact hM' ▸ hM

def GeneratesTraceless {I : Type*} [Fintype I] (D E : Operators I) : Prop :=
  ∀ S : Submodule ℂ (Operators I), LieClosedMatrices S → D ∈ S → E ∈ S →
    ∀ A : Operators I, Matrix.trace A = 0 → A ∈ S

theorem commute_actedPair_of_generatesTraceless {d x : ℕ} (hd : 0 < d) (i : Fin x)
    (X : Operators (PairLabels d x)) (Q : LocalUnitary d)
    (h : GeneratesTraceless (pairSpin d) (sandwich Q.val (pairSpin d)))
    (hD : Commute X (localPairOperator i (pairDifference d)))
    (hQ : Commute X (localPairOperator i (sandwich (pairRotation Q) (pairDifference d))))
    (A : Operators (Fin d)) : Commute X (actedPair i A) := by
  let S := localActionCentralizer i X
  have hclosed : LieClosedMatrices S := fun _ hA _ hB =>
    localActionCentralizer_commutator i X hA hB
  have hs : pairSpin d ∈ S := localActionCentralizer_mem_spin i X hD
  have hrot : sandwich Q.val (pairSpin d) ∈ S := localActionCentralizer_mem_rotated_spin i X Q hQ
  have hone : (1 : Operators (Fin d)) ∈ S := by
    have hpair : pairLieAction d 1 = 0 := by simp [pairLieAction, pairLeft, pairRight]
    change Commute X ((localPairLinear i) (pairLieAction d 1))
    rw [hpair, map_zero]
    exact Commute.zero_right X
  let c := Matrix.trace A / (d : ℂ)
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have htrace : Matrix.trace (A - c • 1) = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
  have hzero := h S hclosed hs hrot (A - c • 1) htrace
  change A ∈ S
  exact (sub_add_cancel A (c • 1)) ▸ S.add_mem hzero (S.smul_mem c hone)

end
end PC004582

#print axioms PC004582.diagonalGapPart_mem
#print axioms PC004582.commute_actedPair_of_generatesTraceless

/- Adjacent matrix units generate the traceless matrices under commutators. -/
namespace PC004582

noncomputable section

open Matrix
open scoped BigOperators Matrix

def matrixUnit {I : Type*} [DecidableEq I] (i j : I) : Operators I := Matrix.single i j 1

private theorem matrixUnit_chain {I : Type*} [Fintype I] [DecidableEq I]
    (i j k : I) (h : i ≠ k) :
    matrixUnit i j * matrixUnit j k - matrixUnit j k * matrixUnit i j = matrixUnit i k := by
  simp [matrixUnit, h, Ne.symm h]

private theorem matrixUnit_bracket_swap {I : Type*} [Fintype I] [DecidableEq I]
    (i j : I) :
    matrixUnit i j * matrixUnit j i - matrixUnit j i * matrixUnit i j =
      matrixUnit i i - matrixUnit j j := by
  simp [matrixUnit]

private theorem matrixUnit_mem_both_of_adjacent {n : ℕ}
    (S : Submodule ℂ (Operators (Fin (n + 1)))) (hs : LieClosedMatrices S)
    (ha : ∀ i : Fin n, matrixUnit i.castSucc i.succ ∈ S ∧ matrixUnit i.succ i.castSucc ∈ S)
    (i j : Fin (n + 1)) (h : i.val < j.val) :
    matrixUnit i j ∈ S ∧ matrixUnit j i ∈ S := by
  let k : Fin n := ⟨j.val - 1, by omega⟩
  have hkj : k.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
  obtain ⟨hu, hl⟩ : matrixUnit k.castSucc j ∈ S ∧ matrixUnit j k.castSucc ∈ S := by
    simpa only [hkj] using ha k
  by_cases hi : i = k.castSucc
  · simpa only [hi] using And.intro hu hl
  · have hip : i.val < k.castSucc.val := by
      have hn : i.val ≠ k.castSucc.val := fun hn => hi (Fin.ext hn)
      change i.val < j.val - 1
      change i.val ≠ j.val - 1 at hn
      omega
    have hdec : k.castSucc.val < j.val := by change j.val - 1 < j.val; omega
    obtain ⟨hua, hla⟩ := matrixUnit_mem_both_of_adjacent S hs ha i k.castSucc hip
    have hij : i ≠ j := fun he => Nat.lt_irrefl _ (by simpa only [he] using h)
    constructor
    · simpa only [matrixUnit_chain i k.castSucc j hij] using hs _ hua _ hu
    · simpa only [matrixUnit_chain j k.castSucc i hij.symm] using hs _ hl _ hla
termination_by j.val
decreasing_by exact hdec

theorem mem_of_trace_zero_of_matrixUnits {I : Type*} [Fintype I] [DecidableEq I]
    (S : Submodule ℂ (Operators I)) (hs : LieClosedMatrices S) (r : I)
    (hunit : ∀ i j : I, i ≠ j → matrixUnit i j ∈ S)
    (A : Operators I) (hA : Matrix.trace A = 0) : A ∈ S := by
  have hdiag (i : I) : matrixUnit i i - matrixUnit r r ∈ S := by
    by_cases hi : i = r
    · simp [hi]
    · simpa only [matrixUnit_bracket_swap] using hs _ (hunit i r hi) _ (hunit r i (Ne.symm hi))
  have hshift (i j : I) :
      Matrix.single i j (A i j) - (if i = j then A i j else 0) • matrixUnit r r ∈ S := by
    have he : Matrix.single i j (A i j) = A i j • matrixUnit i j := by
      ext a b
      simp [matrixUnit, Matrix.single, smul_eq_mul]
    rw [he]
    by_cases h : i = j
    · subst j
      simp only [ite_true, ← smul_sub]
      exact S.smul_mem _ (hdiag i)
    · simpa only [ite_eq_right h, zero_smul, sub_zero] using S.smul_mem (A i j) (hunit i j h)
  have hsum := S.sum_mem fun i (_ : i ∈ Finset.univ) =>
    S.sum_mem (fun j (_ : j ∈ Finset.univ) => hshift i j)
  have ht : (∑ i : I, ∑ j : I, if i = j then A i j else 0) = 0 := by
    simpa [Matrix.trace] using hA
  simp only [Finset.sum_sub_distrib, ← Finset.sum_smul, ht, zero_smul, sub_zero] at hsum
  rw [← Matrix.matrix_eq_sum_single A] at hsum
  exact hsum

theorem mem_of_trace_zero_of_adjacent {n : ℕ}
    (S : Submodule ℂ (Operators (Fin (n + 1)))) (hs : LieClosedMatrices S)
    (ha : ∀ i : Fin n, matrixUnit i.castSucc i.succ ∈ S ∧ matrixUnit i.succ i.castSucc ∈ S)
    (A : Operators (Fin (n + 1))) (hA : Matrix.trace A = 0) : A ∈ S := by
  refine mem_of_trace_zero_of_matrixUnits S hs 0 (fun i j hij => ?_) A hA
  rcases lt_or_gt_of_ne hij with h | h
  · exact (matrixUnit_mem_both_of_adjacent S hs ha i j h).1
  · exact (matrixUnit_mem_both_of_adjacent S hs ha j i h).2

end
end PC004582

#print axioms PC004582.mem_of_trace_zero_of_adjacent

/- Separate adjacent generators by a second diagonal commutator. -/
namespace PC004582

noncomputable section

open Matrix
open scoped BigOperators Matrix

def upperBand {d : ℕ} (A : Operators (Fin d)) : Operators (Fin d) :=
  diagonalGapPart (fun i => (i.val : ℂ)) (-1) A

theorem upperBand_apply {d : ℕ} (A : Operators (Fin d)) (i j : Fin d) :
    upperBand A i j = if i.val + 1 = j.val then A i j else 0 := by
  have hh : (i.val : ℂ) - j.val = -1 ↔ i.val + 1 = j.val := by
    constructor
    · intro h
      have h' : (i.val : ℂ) + 1 = j.val := by linear_combination h
      exact_mod_cast h'
    · intro h
      have h' : (i.val : ℂ) + 1 = j.val := by exact_mod_cast h
      linear_combination h'
  simp [upperBand, diagonalGapPart, hh]

def bandBracketDiagonal {d : ℕ} (A : Operators (Fin d)) (i : Fin d) : ℂ :=
  let N := upperBand A
  (N * Nᴴ - Nᴴ * N) i i

theorem band_bracket_eq_diagonal {d : ℕ} (A : Operators (Fin d)) :
    upperBand A * (upperBand A)ᴴ - (upperBand A)ᴴ * upperBand A =
      Matrix.diagonal (bandBracketDiagonal A) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [bandBracketDiagonal]
  · have hval : i.val ≠ j.val := fun he => h (Fin.ext he)
    have h₁ : (upperBand A * (upperBand A)ᴴ) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rw [Matrix.conjTranspose_apply, upperBand_apply, upperBand_apply]
      by_cases hi : i.val + 1 = k.val <;> by_cases hj : j.val + 1 = k.val
      · exact (h (Fin.ext (by omega))).elim
      all_goals simp only [hi, hj, hval, Ne.symm hval, ite_true, ite_false, star_zero, zero_mul, mul_zero]
    have h₂ : ((upperBand A)ᴴ * upperBand A) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rw [Matrix.conjTranspose_apply, upperBand_apply, upperBand_apply]
      by_cases hi : k.val + 1 = i.val <;> by_cases hj : k.val + 1 = j.val
      · exact (h (Fin.ext (by omega))).elim
      all_goals simp only [hi, hj, hval, Ne.symm hval, ite_true, ite_false, star_zero, zero_mul, mul_zero]
    rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ h, h₁, h₂, sub_zero]

theorem diagonalGapPart_adjoint {I : Type*} (D : I → ℂ) (z : ℂ) (A : Operators I) :
    (diagonalGapPart D z A)ᴴ = diagonalGapPart D (-z) Aᴴ := by
  ext i j
  have hh : D j - D i = z ↔ D i - D j = -z := by
    constructor <;> intro h <;> linear_combination -h
  by_cases h : D i - D j = -z
  · simp [diagonalGapPart, Matrix.conjTranspose_apply, h, hh]
  · simp [diagonalGapPart, Matrix.conjTranspose_apply, h, hh]

private theorem upperBand_adjacent_unit {n : ℕ} (A : Operators (Fin (n + 1)))
    (D : Fin (n + 1) → ℂ)
    (hD : Function.Injective (fun k : Fin n => D k.castSucc - D k.succ)) (k : Fin n) :
    diagonalGapPart D (D k.castSucc - D k.succ) (upperBand A) =
      A k.castSucc k.succ • matrixUnit k.castSucc k.succ := by
  ext i j
  simp only [diagonalGapPart, upperBand_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i.val + 1 = j.val
  · let a : Fin n := ⟨i.val, by omega⟩
    have hai : a.castSucc = i := Fin.ext rfl
    have haj : a.succ = j := Fin.ext h
    rw [← hai, ← haj]
    by_cases hk : a = k
    · simp [hk, matrixUnit]
    · have he : D a.castSucc - D a.succ ≠ D k.castSucc - D k.succ := fun h' => hk (hD h')
      have hi : k.castSucc ≠ a.castSucc := fun h' => hk (Fin.ext (congrArg Fin.val h').symm)
      simp [matrixUnit, Matrix.single, he, hi]
  · have hp : ¬(k.castSucc = i ∧ k.succ = j) := by
      rintro ⟨rfl, rfl⟩
      exact h rfl
    simp [matrixUnit, Matrix.single, h, hp]

def AdjacentBandCriterion {n : ℕ} (A : Operators (Fin (n + 1))) : Prop :=
  (∀ k : Fin n, A k.castSucc k.succ ≠ 0) ∧
    Function.Injective (fun k : Fin n => bandBracketDiagonal A k.castSucc - bandBracketDiagonal A k.succ)

theorem generatesTraceless_of_adjacentBand {n : ℕ} (A : Operators (Fin (n + 1)))
    (hA : Aᴴ = A) (h : AdjacentBandCriterion A) :
    GeneratesTraceless (pairSpin (n + 1)) A := by
  intro S hs hSpin hE X hX
  let B := upperBand A
  let D := bandBracketDiagonal A
  have hB : B ∈ S := diagonalGapPart_mem S hs _ hSpin (-1) hE
  have hBstar : Bᴴ ∈ S := by
    rw [show B = diagonalGapPart (fun i : Fin (n + 1) => (i.val : ℂ)) (-1) A from rfl,
      diagonalGapPart_adjoint, hA, neg_neg]
    exact diagonalGapPart_mem S hs _ hSpin 1 hE
  have hDiag : Matrix.diagonal D ∈ S := by
    rw [← band_bracket_eq_diagonal]
    exact hs _ hB _ hBstar
  apply mem_of_trace_zero_of_adjacent S hs _ X hX
  intro k
  let z := D k.castSucc - D k.succ
  let c := A k.castSucc k.succ
  have hc : c ≠ 0 := h.1 k
  have he : diagonalGapPart D z B = c • matrixUnit k.castSucc k.succ :=
    upperBand_adjacent_unit A D h.2 k
  have hupper := diagonalGapPart_mem S hs D hDiag z hB
  have hlower := diagonalGapPart_mem S hs D hDiag (-z) hBstar
  rw [he] at hupper
  rw [← diagonalGapPart_adjoint, he, Matrix.conjTranspose_smul] at hlower
  have hadj : (matrixUnit k.castSucc k.succ : Operators (Fin (n + 1)))ᴴ =
      matrixUnit k.succ k.castSucc := by simp [matrixUnit, Matrix.conjTranspose_single]
  rw [hadj] at hlower
  constructor
  · simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using S.smul_mem c⁻¹ hupper
  · have hv : star c ≠ 0 := by simpa using hc
    simpa only [smul_smul, inv_mul_cancel₀ hv, one_smul] using S.smul_mem (star c)⁻¹ hlower

end
end PC004582

#print axioms PC004582.generatesTraceless_of_adjacentBand

/- A real analytic test for generation of traceless matrices. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary MeasureTheory Matrix
open scoped BigOperators Matrix

def bandGap {n : ℕ} (A : Operators (Fin (n + 1))) (i : Fin n) : ℂ :=
  bandBracketDiagonal A i.castSucc - bandBracketDiagonal A i.succ

def bandCriterionScore {n : ℕ} (A : Operators (Fin (n + 1))) : ℝ :=
  (∏ i : Fin n, Complex.normSq (A i.castSucc i.succ)) *
    ∏ i : Fin n, ∏ j : Fin n, if i = j then 1 else Complex.normSq (bandGap A i - bandGap A j)

theorem bandCriterionScore_ne_zero_iff {n : ℕ} (A : Operators (Fin (n + 1))) :
    bandCriterionScore A ≠ 0 ↔ AdjacentBandCriterion A := by
  unfold bandCriterionScore AdjacentBandCriterion
  simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨fun i hz => hn i (Complex.normSq_eq_zero.mpr hz), fun i j he => ?_⟩
    change bandGap A i = bandGap A j at he
    by_contra hij
    exact h i j (by simp only [ite_eq_right hij, he, sub_self, map_zero])
  · rintro ⟨hn, h⟩
    refine ⟨fun i hz => hn i (Complex.normSq_eq_zero.mp hz), fun i j => ?_⟩
    change Function.Injective (bandGap A) at h
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij]
      exact fun he => hij (h (sub_eq_zero.mp (Complex.normSq_eq_zero.mp he)))

private theorem analyticAt_entry_mul {d : ℕ} {A B : ℝ → Operators (Fin d)} {t : ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) t)
    (hB : ∀ i j, AnalyticAt ℝ (fun x => B x i j) t) (i j : Fin d) :
    AnalyticAt ℝ (fun x => (A x * B x) i j) t := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hA i k).mul (hB k j)

private theorem analyticAt_entry_adjoint {d : ℕ} {A : ℝ → Operators (Fin d)} {t : ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) t) (i j : Fin d) :
    AnalyticAt ℝ (fun x => (A x)ᴴ i j) t :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hA j i)

private theorem analyticAt_normSq_fun {f : ℝ → ℂ} {t : ℝ} (h : AnalyticAt ℝ f t) :
    AnalyticAt ℝ (fun x => Complex.normSq (f x)) t := by
  have hr := (Complex.reCLM.analyticAt _).comp h
  have hi := (Complex.imCLM.analyticAt _).comp h
  exact (hr.mul hr).add (hi.mul hi)

theorem analyticAt_bandCriterionScore {n : ℕ} {A : ℝ → Operators (Fin (n + 1))} {t : ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) t) :
    AnalyticAt ℝ (fun x => bandCriterionScore (A x)) t := by
  have hB (i j : Fin (n + 1)) : AnalyticAt ℝ (fun x => upperBand (A x) i j) t := by
    simp only [upperBand_apply]
    by_cases h : i.val + 1 = j.val
    · simpa only [h, ite_true] using hA i j
    · simp only [h, ite_false]
      exact analyticAt_const
  have hBstar := analyticAt_entry_adjoint hB
  have hDiag (i : Fin (n + 1)) : AnalyticAt ℝ (fun x => bandBracketDiagonal (A x) i) t :=
    (analyticAt_entry_mul hB hBstar i i).sub (analyticAt_entry_mul hBstar hB i i)
  have hGap (i : Fin n) : AnalyticAt ℝ (fun x => bandGap (A x) i) t :=
    (hDiag i.castSucc).sub (hDiag i.succ)
  unfold bandCriterionScore
  apply AnalyticAt.mul
  · exact Finset.analyticAt_fun_prod _ fun i _ => analyticAt_normSq_fun (hA i.castSucc i.succ)
  · apply Finset.analyticAt_fun_prod
    intro i _
    apply Finset.analyticAt_fun_prod
    intro j _
    by_cases hij : i = j
    · simp only [hij, ite_true]
      exact analyticAt_const
    · simp only [hij, ite_false]
      exact analyticAt_normSq_fun ((hGap i).sub (hGap j))

private theorem continuous_bandCriterionScore (n : ℕ) :
    Continuous (bandCriterionScore (n := n)) := by
  have hB : Continuous (upperBand (d := n + 1)) := by
    apply continuous_matrix
    intro i j
    simp only [upperBand_apply]
    by_cases h : i.val + 1 = j.val
    · simp only [h, ite_true]
      exact continuous_id.matrix_elem i j
    · simp only [h, ite_false]
      exact continuous_const
  have hBstar : Continuous (fun A : Operators (Fin (n + 1)) => (upperBand A)ᴴ) := by
    apply continuous_matrix
    intro i j
    exact continuous_star.comp (hB.matrix_elem j i)
  have hDiag (i : Fin (n + 1)) : Continuous fun A : Operators (Fin (n + 1)) => bandBracketDiagonal A i :=
    ((hB.mul hBstar).sub (hBstar.mul hB)).matrix_elem i i
  have hGap (i : Fin n) : Continuous fun A : Operators (Fin (n + 1)) => bandGap A i :=
    (hDiag i.castSucc).sub (hDiag i.succ)
  unfold bandCriterionScore
  apply Continuous.mul
  · exact continuous_finsetProd _ fun i _ => Complex.continuous_normSq.comp (continuous_id.matrix_elem i.castSucc i.succ)
  · apply continuous_finsetProd
    intro i _
    apply continuous_finsetProd
    intro j _
    by_cases hij : i = j
    · simp only [hij, ite_true]
      exact continuous_const
    · simp only [hij, ite_false]
      exact Complex.continuous_normSq.comp ((hGap i).sub (hGap j))

theorem haar_ae_generatesTraceless_of_band_witness {n : ℕ} (U : LocalUnitary (n + 1))
    (hU : AdjacentBandCriterion (sandwich U.val (pairSpin (n + 1)))) :
    ∀ᵐ Q ∂localHaar (n + 1), GeneratesTraceless (pairSpin (n + 1)) (sandwich Q.val (pairSpin (n + 1))) := by
  let f (Q : LocalUnitary (n + 1)) := bandCriterionScore (sandwich Q.val (pairSpin (n + 1)))
  have hcont : Continuous f := by
    apply (continuous_bandCriterionScore n).comp
    change Continuous (fun Q : LocalUnitary (n + 1) => Q.val * pairSpin (n + 1) * Q.valᴴ)
    exact (continuous_subtype_val.mul continuous_const).mul (continuous_star.comp continuous_subtype_val)
  have hn : ∃ Q, f Q ≠ 0 := ⟨U, (bandCriterionScore_ne_zero_iff _).mpr hU⟩
  have he := haar_ae_ne_zero_of_entry_analytic f hcont hn (by
    intro a t ha
    apply analyticAt_bandCriterionScore
    exact analyticAt_entry_mul (analyticAt_entry_mul ha (fun _ _ => analyticAt_const))
      (analyticAt_entry_adjoint ha))
  refine he.mono fun Q hQ => generatesTraceless_of_adjacentBand _ ?_ ((bandCriterionScore_ne_zero_iff _).mp hQ)
  change (Q.val * pairSpin (n + 1) * Q.valᴴ)ᴴ = Q.val * pairSpin (n + 1) * Q.valᴴ
  have hs : (pairSpin (n + 1))ᴴ = pairSpin (n + 1) := by simp [pairSpin, Matrix.diagonal_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hs, mul_assoc]

end
end PC004582

#print axioms PC004582.haar_ae_generatesTraceless_of_band_witness

/- The adjacent gaps of the band commutator can be read from squared weights. -/
namespace PC004582

noncomputable section

open Matrix
open scoped BigOperators Matrix ComplexConjugate

def bandWeightDiagonal {n : ℕ} (w : Fin n → ℂ) (i : Fin (n + 1)) : ℂ :=
  (∑ k : Fin n, if k.castSucc = i then w k else 0) -
    ∑ k : Fin n, if k.succ = i then w k else 0

def bandWeightGap {n : ℕ} (w : Fin n → ℂ) (k : Fin n) : ℂ :=
  bandWeightDiagonal w k.castSucc - bandWeightDiagonal w k.succ

theorem bandBracketDiagonal_eq_weightDiagonal {n : ℕ} (A : Operators (Fin (n + 1))) (i : Fin (n + 1)) :
    bandBracketDiagonal A i = bandWeightDiagonal
      (fun k => (Complex.normSq (A k.castSucc k.succ) : ℂ)) i := by
  unfold bandBracketDiagonal bandWeightDiagonal
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  congr 1
  · rw [Fin.sum_univ_succ]
    have h0 : i.val + 1 ≠ (0 : Fin (n + 1)).val := by simp
    simp only [upperBand_apply _ _ 0, h0, ite_false, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k.castSucc = i
    · subst i
      simp only [upperBand_apply, Fin.val_castSucc, Fin.val_succ, ite_true]
      exact Complex.mul_conj _
    · have he : i.val + 1 ≠ k.succ.val := fun hh => h (Fin.ext (by simp at hh ⊢; omega))
      simp only [upperBand_apply, he, ite_false, h, zero_mul]
  · rw [Fin.sum_univ_castSucc]
    have hn : (Fin.last n).val + 1 ≠ i.val := by
      have hi := i.isLt
      simp only [Fin.val_last]
      omega
    simp only [upperBand_apply _ (Fin.last n), hn, ite_false, star_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k.succ = i
    · subst i
      simp only [upperBand_apply, Fin.val_castSucc, Fin.val_succ, ite_true]
      rw [mul_comm]
      exact Complex.mul_conj _
    · have he : k.castSucc.val + 1 ≠ i.val := fun hh => h (Fin.ext hh)
      simp only [upperBand_apply, he, ite_false, h, star_zero, zero_mul]

theorem bandGap_eq_weightGap {n : ℕ} (A : Operators (Fin (n + 1))) (i : Fin n) :
    bandGap A i = bandWeightGap (fun k => (Complex.normSq (A k.castSucc k.succ) : ℂ)) i := by
  simp only [bandGap, bandWeightGap, bandBracketDiagonal_eq_weightDiagonal]

private theorem sum_castSuccWeight {n : ℕ} (w : Fin n → ℂ) (i : Fin n) :
    (∑ k : Fin n, if k.castSucc = i.castSucc then w k else 0) = w i := by
  simp [Fin.castSucc_inj]

private theorem sum_succWeight {n : ℕ} (w : Fin n → ℂ) (i : Fin n) :
    (∑ k : Fin n, if k.succ = i.succ then w k else 0) = w i := by
  simp [Fin.succ_inj]

private theorem sum_nextWeight {n : ℕ} (w : Fin n → ℂ) (i : Fin n) :
    (∑ k : Fin n, if k.castSucc = i.succ then w k else 0) =
      if hi : i.val + 1 < n then w ⟨i.val + 1, hi⟩ else 0 := by
  by_cases hi : i.val + 1 < n
  · let j : Fin n := ⟨i.val + 1, hi⟩
    have hj : j.castSucc = i.succ := Fin.ext rfl
    rw [← hj, sum_castSuccWeight]
    simp [hi, j]
  · simp only [hi, dite_false]
    refine Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hi ?_
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    have hk := k.isLt
    omega

private theorem sum_prevWeight {n : ℕ} (w : Fin n → ℂ) (i : Fin n) :
    (∑ k : Fin n, if k.succ = i.castSucc then w k else 0) =
      if 0 < i.val then w ⟨i.val - 1, by have := i.isLt; omega⟩ else 0 := by
  by_cases hi : 0 < i.val
  · let j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hj : j.succ = i.castSucc := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
    rw [← hj, sum_succWeight]
    simp [hi, j]
  · simp only [hi, ite_false]
    refine Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hi ?_
    have h' := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at h'
    omega

private theorem bandWeightGap_geometric {n : ℕ} (i : Fin n) :
    bandWeightGap (fun k : Fin n => (4 : ℂ) ^ k.val) i =
      2 * (4 : ℂ) ^ i.val -
        (if 0 < i.val then 4 ^ (i.val - 1) else 0) -
        (if i.val + 1 < n then 4 ^ (i.val + 1) else 0) := by
  unfold bandWeightGap bandWeightDiagonal
  rw [sum_castSuccWeight, sum_succWeight, sum_prevWeight, sum_nextWeight]
  split_ifs <;> ring

private def realGeometricGap {n : ℕ} (i : Fin n) : ℝ :=
  2 * (4 : ℝ) ^ i.val -
    (if 0 < i.val then 4 ^ (i.val - 1) else 0) -
    (if i.val + 1 < n then 4 ^ (i.val + 1) else 0)

private theorem four_pow_succ_of_pos (k : ℕ) (hk : 0 < k) :
    (4 : ℝ) ^ k = 4 ^ (k - 1) * 4 := by
  calc
    (4 : ℝ) ^ k = 4 ^ (k - 1 + 1) := congrArg (fun n : ℕ => (4 : ℝ) ^ n) (by omega)
    _ = _ := pow_succ _ _

private theorem geometricGap_last_pos {n : ℕ} (i : Fin n) (hi : ¬i.val + 1 < n) :
    0 < realGeometricGap i := by
  unfold realGeometricGap
  rw [ite_eq_right hi, sub_zero]
  by_cases hz : 0 < i.val
  · rw [ite_eq_left hz, four_pow_succ_of_pos i.val hz]
    have hp : 0 < (4 : ℝ) ^ (i.val - 1) := by positivity
    nlinarith
  · rw [ite_eq_right hz, sub_zero]
    positivity

private theorem geometricGap_first {n : ℕ} (i : Fin n) (hi : i.val = 0) (hn : i.val + 1 < n) :
    realGeometricGap i = -2 := by
  unfold realGeometricGap
  rw [ite_eq_left hn, hi]
  norm_num

private theorem geometricGap_middle {n : ℕ} (i : Fin n) (hi : 0 < i.val) (hn : i.val + 1 < n) :
    realGeometricGap i = -9 * (4 : ℝ) ^ (i.val - 1) := by
  unfold realGeometricGap
  rw [ite_eq_left hi, ite_eq_left hn, pow_succ (4 : ℝ) i.val,
    four_pow_succ_of_pos i.val hi]
  ring

private theorem realGeometricGap_injective (n : ℕ) : Function.Injective (realGeometricGap (n := n)) := by
  have hlt (i j : Fin n) (hij : i.val < j.val) : realGeometricGap i ≠ realGeometricGap j := by
    have hi := i.isLt
    have hj := j.isLt
    have hin : i.val + 1 < n := by omega
    have hj0 : 0 < j.val := by omega
    by_cases hjn : j.val + 1 < n
    · rw [geometricGap_middle j hj0 hjn]
      by_cases hi0 : i.val = 0
      · rw [geometricGap_first i hi0 hin]
        have hp : 1 ≤ (4 : ℝ) ^ (j.val - 1) := one_le_pow₀ (by norm_num)
        linarith
      · rw [geometricGap_middle i (by omega) hin]
        have hp : (4 : ℝ) ^ (i.val - 1) < (4 : ℝ) ^ (j.val - 1) :=
          (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 4)) (by omega)
        linarith
    · have hjp := geometricGap_last_pos j hjn
      by_cases hi0 : i.val = 0
      · rw [geometricGap_first i hi0 hin]
        linarith
      · rw [geometricGap_middle i (by omega) hin]
        have hp : 0 < (4 : ℝ) ^ (i.val - 1) := by positivity
        linarith
  intro i j he
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact (hlt i j h he).elim
  · exact h
  · exact (hlt j i h he.symm).elim

theorem bandWeightGap_geometric_injective (n : ℕ) :
    Function.Injective (bandWeightGap (fun k : Fin n => (4 : ℂ) ^ k.val)) := by
  intro i j h
  apply realGeometricGap_injective n
  rw [bandWeightGap_geometric i, bandWeightGap_geometric j] at h
  have hc (k : Fin n) : ((realGeometricGap k : ℝ) : ℂ) =
      2 * (4 : ℂ) ^ k.val -
        (if 0 < k.val then 4 ^ (k.val - 1) else 0) -
        (if k.val + 1 < n then 4 ^ (k.val + 1) else 0) := by
    unfold realGeometricGap
    split_ifs <;> push_cast <;> rfl
  exact Complex.ofReal_injective ((hc i).trans (h.trans (hc j).symm))

end
end PC004582

#print axioms PC004582.bandBracketDiagonal_eq_weightDiagonal
#print axioms PC004582.bandWeightGap_geometric_injective

/- Separate adjacent gaps using limits of normalized entries of a curve. -/
namespace PC004582

noncomputable section

open Filter Matrix Set
open scoped BigOperators Topology Matrix

private theorem bandWeightGap_mul {n : ℕ} (c : ℂ) (w : Fin n → ℂ) (k : Fin n) :
    bandWeightGap (fun i => c * w i) k = c * bandWeightGap w k := by
  simp only [bandWeightGap, bandWeightDiagonal, mul_sub, Finset.mul_sum, mul_ite, mul_zero]

private theorem bandGap_smul {n : ℕ} (c : ℂ) (A : Operators (Fin (n + 1))) (i : Fin n) :
    bandGap (c • A) i = (Complex.normSq c : ℂ) * bandGap A i := by
  rw [bandGap_eq_weightGap, bandGap_eq_weightGap, ← bandWeightGap_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.ofReal_mul]

private theorem adjacentBandCriterion_of_smul {n : ℕ} (c : ℂ) (A : Operators (Fin (n + 1)))
    (h : AdjacentBandCriterion (c • A)) : AdjacentBandCriterion A := by
  constructor
  · intro i hz
    exact h.1 i (by simp [Matrix.smul_apply, hz])
  · intro i j he
    apply h.2
    change bandGap (c • A) i = bandGap (c • A) j
    simp only [bandGap_smul, show bandGap A i = bandGap A j from he]

private theorem tendsto_bandWeightGap {n : ℕ} {X : Type*} {l : Filter X}
    {w : X → Fin n → ℂ} {a : Fin n → ℂ} (h : ∀ k, Tendsto (fun x => w x k) l (𝓝 (a k))) (i : Fin n) :
    Tendsto (fun x => bandWeightGap (w x) i) l (𝓝 (bandWeightGap a i)) := by
  have hDiag (j : Fin (n + 1)) : Tendsto (fun x => bandWeightDiagonal (w x) j) l
      (𝓝 (bandWeightDiagonal a j)) := by
    unfold bandWeightDiagonal
    apply Tendsto.sub
    · apply tendsto_finset_sum
      intro k _
      by_cases hk : k.castSucc = j
      · simpa only [hk, ite_true] using h k
      · simp only [hk, ite_false]
        exact tendsto_const_nhds
    · apply tendsto_finset_sum
      intro k _
      by_cases hk : k.succ = j
      · simpa only [hk, ite_true] using h k
      · simp only [hk, ite_false]
        exact tendsto_const_nhds
  exact (hDiag i.castSucc).sub (hDiag i.succ)

private theorem eventually_ne_zero_of_tendsto {T : Type*} {l : Filter T} {f : T → ℂ}
    {a : ℂ} (hf : Tendsto f l (𝓝 a)) (ha : a ≠ 0) : ∀ᶠ x in l, f x ≠ 0 :=
  hf (isClosed_singleton.isOpen_compl.mem_nhds ha)

theorem exists_adjacentBandCriterion_of_entry_limits {n : ℕ} (A : ℝ → Operators (Fin (n + 1)))
    (h : ∀ i : Fin n, Tendsto
      (fun t : ℝ => (t : ℂ)⁻¹ * A t i.castSucc i.succ) (𝓝[≠] (0 : ℝ)) (𝓝 ((2 : ℂ) ^ i.val))) :
    ∃ t : ℝ, AdjacentBandCriterion (A t) := by
  let B (t : ℝ) := (t : ℂ)⁻¹ • A t
  have hB (i : Fin n) : Tendsto (fun t => B t i.castSucc i.succ) (𝓝[≠] (0 : ℝ))
      (𝓝 ((2 : ℂ) ^ i.val)) := h i
  have hcoeff : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i : Fin n, B t i.castSucc i.succ ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    exact eventually_ne_zero_of_tendsto (hB i) (pow_ne_zero _ (by norm_num))
  have hweights (k : Fin n) : Tendsto
      (fun t : ℝ => (Complex.normSq (B t k.castSucc k.succ) : ℂ)) (𝓝[≠] (0 : ℝ))
      (𝓝 ((4 : ℂ) ^ k.val)) := by
    have hc : Tendsto (fun z : ℂ => (Complex.normSq z : ℂ)) (𝓝 ((2 : ℂ) ^ k.val))
        (𝓝 ((Complex.normSq ((2 : ℂ) ^ k.val) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp Complex.continuous_normSq).continuousAt
    have htwo : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
    simpa only [Function.comp_def, map_pow, htwo, Complex.ofReal_pow, Complex.ofReal_ofNat] using
      hc.comp (hB k)
  let g := bandWeightGap (fun k : Fin n => (4 : ℂ) ^ k.val)
  have hg (k : Fin n) : Tendsto (fun t => bandGap (B t) k) (𝓝[≠] (0 : ℝ)) (𝓝 (g k)) := by
    simp only [bandGap_eq_weightGap]
    exact tendsto_bandWeightGap hweights k
  have hd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i j : Fin n, i ≠ j → bandGap (B t) i ≠ bandGap (B t) j := by
    simp only [Filter.eventually_all]
    intro i j hij
    have hne : g i - g j ≠ 0 :=
      sub_ne_zero.mpr (fun hz => hij (bandWeightGap_geometric_injective n hz))
    exact (eventually_ne_zero_of_tendsto ((hg i).sub (hg j)) hne).mono
      (fun _ h => sub_ne_zero.mp h)
  obtain ⟨t, hs, hi⟩ := (hcoeff.and hd).exists
  refine ⟨t, adjacentBandCriterion_of_smul ((t : ℂ)⁻¹) (A t) ⟨hs, ?_⟩⟩
  intro i j he
  by_contra hn
  exact hi i j hn he

end
end PC004582

#print axioms PC004582.exists_adjacentBandCriterion_of_entry_limits

/- A skew-adjoint curve gives a witness for the adjacent-band test. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary MeasureTheory Matrix Filter Complex
open scoped Matrix Matrix.Norms.L2Operator Topology

private def geometricUpper (n : ℕ) : Operators (Fin (n + 1)) :=
  fun i j => if i.val + 1 = j.val then (2 : ℂ) ^ i.val else 0

private def bandSkew (n : ℕ) : Operators (Fin (n + 1)) :=
  geometricUpper n - (geometricUpper n)ᴴ

private theorem bandSkew_adjoint (n : ℕ) : (bandSkew n)ᴴ = -bandSkew n := by
  simp [bandSkew, Matrix.conjTranspose_sub, neg_sub]

private def bandGenerator (n : ℕ) : selfAdjoint (MemoryMatrix (n + 1)) :=
  ⟨(-Complex.I) • bandSkew n, by
    change ((-Complex.I) • bandSkew n)ᴴ = (-Complex.I) • bandSkew n
    rw [Matrix.conjTranspose_smul, bandSkew_adjoint]
    simp [neg_smul, smul_neg]⟩

private def bandOrbit (n : ℕ) (t : ℝ) : LocalUnitary (n + 1) :=
  matrixUnitaryOrbit (bandGenerator n) t

private theorem bandOrbit_val (n : ℕ) (t : ℝ) : (bandOrbit n t).val =
    NormedSpace.exp (t • bandSkew n) := by
  change NormedSpace.exp (Complex.I • (t • ((-Complex.I) • bandSkew n))) = _
  rw [smul_comm Complex.I t, smul_smul]
  have h : Complex.I * (-Complex.I) = 1 := by simp
  rw [h, one_smul]

private theorem bandOrbit_adjoint (n : ℕ) (t : ℝ) : (bandOrbit n t).valᴴ =
    NormedSpace.exp (t • (-bandSkew n)) := by
  have h := matrixUnitaryOrbit_add (bandGenerator n) (-t) t
  have hmul : bandOrbit n (-t) * bandOrbit n t = 1 := by
    simpa only [neg_add_cancel, matrixUnitaryOrbit_zero, bandOrbit] using h.symm
  have he : bandOrbit n (-t) = (bandOrbit n t)⁻¹ := by
    calc
      _ = (bandOrbit n (-t) * bandOrbit n t) * (bandOrbit n t)⁻¹ := by simp [mul_assoc]
      _ = _ := by rw [hmul, one_mul]
  change ((bandOrbit n t)⁻¹).val = _
  rw [← he, bandOrbit_val, neg_smul, smul_neg]

private def bandOrbitSpin (n : ℕ) (t : ℝ) : Operators (Fin (n + 1)) :=
  sandwich (bandOrbit n t).val (pairSpin (n + 1))

private theorem bandOrbitSpin_entry_zero {n : ℕ} (k : Fin n) :
    bandOrbitSpin n 0 k.castSucc k.succ = 0 := by
  have hu : bandOrbit n 0 = 1 := matrixUnitaryOrbit_zero (bandGenerator n)
  have hne : k.castSucc ≠ k.succ := by
    intro h
    have he := congrArg Fin.val h
    simp at he
  change ((bandOrbit n 0).val * pairSpin (n + 1) * (bandOrbit n 0).valᴴ) k.castSucc k.succ = 0
  rw [hu]
  change ((1 : MemoryMatrix (n + 1)) * pairSpin (n + 1) * (1 : MemoryMatrix (n + 1))ᴴ)
      k.castSucc k.succ = 0
  rw [Matrix.conjTranspose_one, one_mul, mul_one]
  exact Matrix.diagonal_apply_ne _ hne

private theorem bandOrbitSpin_entry_derivative {n : ℕ} (k : Fin n) :
    HasDerivAt (fun t : ℝ => bandOrbitSpin n t k.castSucc k.succ)
      ((2 : ℂ) ^ k.val) 0 := by
  let _ : NormedAlgebra ℝ (MemoryMatrix (n + 1)) := NormedAlgebra.restrictScalars ℝ ℂ _
  let Z := pairSpin (n + 1)
  let F := bandSkew n
  have hp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • F)) F 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) F 0
  have hm : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-F))) (-F) 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-F) 0
  have he : HasDerivAt (bandOrbitSpin n) (F * Z - Z * F) 0 := by
    have heq (t : ℝ) : bandOrbitSpin n t = NormedSpace.exp (t • F) * Z * NormedSpace.exp (t • (-F)) := by
      change (bandOrbit n t).val * Z * (bandOrbit n t).valᴴ = _
      rw [bandOrbit_adjoint, bandOrbit_val]
    rw [show bandOrbitSpin n = _ from funext heq]
    simpa only [Pi.mul_def, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, mul_neg, sub_eq_add_neg]
      using (hp.mul_const Z).mul hm
  have hderiv := (matrixEntryLinear k.castSucc k.succ).hasFDerivAt.comp_hasDerivAt 0 he
  have hentry : (F * Z - Z * F) k.castSucc k.succ = (2 : ℂ) ^ k.val := by
    have he : F k.castSucc k.succ = (2 : ℂ) ^ k.val := by
      change (geometricUpper n - (geometricUpper n)ᴴ) k.castSucc k.succ = _
      have hbad : k.val + 1 + 1 ≠ k.val := by omega
      simp [geometricUpper, Matrix.conjTranspose_apply, hbad]
    change (F * pairSpin (n + 1) - pairSpin (n + 1) * F) k.castSucc k.succ = _
    rw [← neg_sub, Matrix.neg_apply, pairSpin_commutator_entry, he]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  simpa only [Function.comp_def, matrixEntryLinear_apply, hentry] using hderiv

theorem exists_adjacentBand_witness (n : ℕ) :
    ∃ U : LocalUnitary (n + 1), AdjacentBandCriterion (sandwich U.val (pairSpin (n + 1))) := by
  obtain ⟨t, ht⟩ := exists_adjacentBandCriterion_of_entry_limits (bandOrbitSpin n) (by
    intro k
    have he : slope (fun t : ℝ => bandOrbitSpin n t k.castSucc k.succ) 0 =
        (fun t : ℝ => (t : ℂ)⁻¹ * bandOrbitSpin n t k.castSucc k.succ) := by
      funext t
      rw [slope_def_module, sub_zero, bandOrbitSpin_entry_zero, sub_zero, Complex.real_smul, Complex.ofReal_inv]
    rw [← he]
    exact (bandOrbitSpin_entry_derivative k).tendsto_slope)
  exact ⟨bandOrbit n t, ht⟩

theorem haar_ae_generatesTraceless_spin (d : ℕ) (hd : 0 < d) :
    ∀ᵐ Q ∂localHaar d, GeneratesTraceless (pairSpin d) (sandwich Q.val (pairSpin d)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨U, hU⟩ := exists_adjacentBand_witness n
  exact haar_ae_generatesTraceless_of_band_witness U hU

end
end PC004582

#print axioms PC004582.haar_ae_generatesTraceless_spin

/- Passing a local commuting constraint to each matrix slice. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped BigOperators Matrix Classical

def pairSlice {d n : ℕ} (i : Fin (n + 1)) (X : Operators (PairLabels d (n + 1)))
    (a b : PairLabels d n) : Operators (Wire d) :=
  fun u v => X (i.insertNth u a) (i.insertNth v b)

private theorem localPairOperator_insertNth {d n : ℕ} (i : Fin (n + 1))
    (A : Operators (Wire d)) (a b : PairLabels d n) (u v : Wire d) :
    localPairOperator i A (i.insertNth u a) (i.insertNth v b) =
      A u v * (1 : Operators (PairLabels d n)) a b := by
  simp only [localPairOperator, productMatrix]
  rw [Fin.prod_univ_succAbove _ i]
  simp only [ite_true, Fin.insertNth_apply_same, Fin.succAbove_ne, ite_false, Fin.insertNth_apply_succAbove]
  have h : (∏ j, (1 : Operators (Wire d)) (a j) (b j)) = (1 : Operators (PairLabels d n)) a b :=
    congrFun (congrFun (productMatrix_one (I := Fin n) (S := Wire d)) a) b
  rw [h]

private theorem sum_over_insertNth {d n : ℕ} (i : Fin (n + 1))
    (f : PairLabels d (n + 1) → ℂ) :
    ∑ c, f c = ∑ u : Wire d, ∑ a : PairLabels d n, f (i.insertNth u a) := by
  rw [← Fintype.sum_prod_type (fun z : Wire d × PairLabels d n => f (i.insertNth z.1 z.2))]
  exact Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => Wire d) i).symm _ _ (by
    intro b
    change f b = f ((Fin.insertNthEquiv (fun _ => Wire d) i) ((Fin.insertNthEquiv (fun _ => Wire d) i).symm b))
    rw [Equiv.apply_symm_apply])

theorem pairSlice_mul_local {d n : ℕ} (i : Fin (n + 1)) (X : Operators (PairLabels d (n + 1)))
    (a b : PairLabels d n) (A : Operators (Wire d)) :
    pairSlice i (X * localPairOperator i A) a b = pairSlice i X a b * A := by
  ext u v
  simp only [pairSlice, Matrix.mul_apply]
  rw [sum_over_insertNth i]
  apply Finset.sum_congr rfl
  intro w _
  simp only [localPairOperator_insertNth]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    rw [Matrix.one_apply_ne hc, mul_zero, mul_zero]
  · simp

theorem pairSlice_local_mul {d n : ℕ} (i : Fin (n + 1)) (X : Operators (PairLabels d (n + 1)))
    (a b : PairLabels d n) (A : Operators (Wire d)) :
    pairSlice i (localPairOperator i A * X) a b = A * pairSlice i X a b := by
  ext u v
  simp only [pairSlice, Matrix.mul_apply]
  rw [sum_over_insertNth i]
  apply Finset.sum_congr rfl
  intro w _
  simp only [localPairOperator_insertNth]
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    rw [Matrix.one_apply_ne (Ne.symm hc), mul_zero, zero_mul]
  · simp

theorem commute_pairSlice {d n : ℕ} (i : Fin (n + 1)) {X : Operators (PairLabels d (n + 1))}
    (a b : PairLabels d n) {A : Operators (Wire d)}
    (h : Commute X (localPairOperator i A)) : Commute (pairSlice i X a b) A := by
  show pairSlice i X a b * A = A * pairSlice i X a b
  rw [← pairSlice_mul_local, ← pairSlice_local_mul, h.eq]

end
end PC004582

#print axioms PC004582.commute_pairSlice

/- The root-space constraints for the conjugation representation. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped BigOperators Matrix Kronecker

private def rootWeight {d : ℕ} (r : Fin d) (u : Wire d) : ℂ :=
  (if r = u.1 then 1 else 0) - (if r = u.2 then 1 else 0)

private theorem diagonal_pairLieAction {d : ℕ} (r : Fin d) :
    pairLieAction d (matrixUnit r r) = Matrix.diagonal (rootWeight r) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  change (matrixUnit r r ⊗ₖ (1 : Operators (Fin d)) -
    (1 : Operators (Fin d)) ⊗ₖ (matrixUnit r r)ᵀ) (i, j) (k, l) = _
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [matrixUnit, Matrix.single, rootWeight, Matrix.diagonal_apply, Matrix.one_apply, hi, hj,
      eq_comm (a := r)] <;> grind

private theorem rootWeight_eq_of_ne_zero {d : ℕ} {Y : Operators (Wire d)}
    (hY : ∀ A, Commute Y (pairLieAction d A)) {u v : Wire d} (h : Y u v ≠ 0) (r : Fin d) :
    rootWeight r u = rootWeight r v := by
  have he := congrFun (congrFun (hY (matrixUnit r r)).eq u) v
  rw [diagonal_pairLieAction, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (Y u v)] at he
  exact mul_right_cancel₀ h he.symm

theorem pairCentralizer_offDiagonal {d : ℕ} {Y : Operators (Wire d)}
    (hY : ∀ A, Commute Y (pairLieAction d A)) {i j : Fin d} (hij : i ≠ j)
    (u : Wire d) (hu : u ≠ (i, j)) : Y u (i, j) = 0 := by
  by_contra hn
  have hi := rootWeight_eq_of_ne_zero hY hn i
  have hj := rootWeight_eq_of_ne_zero hY hn j
  simp [rootWeight, hij, hij.symm] at hi hj
  have hui : i = u.1 := by
    by_contra hn
    rw [ite_eq_right hn] at hi
    by_cases ht : i = u.2 <;> norm_num [ht] at hi
  have huj : j = u.2 := by
    by_contra hn
    rw [ite_eq_right hn] at hj
    by_cases ht : j = u.1 <;> norm_num [ht] at hj
  exact hu (Prod.ext hui.symm huj.symm)

def pairImage {d : ℕ} (Y : Operators (Wire d)) : Operators (Fin d) →ₗ[ℂ] Operators (Fin d) where
  toFun B i j := Y.mulVec (fun u => B u.1 u.2) (i, j)
  map_add' A B := by
    ext i j
    change ∑ u : Wire d, Y (i, j) u * (A + B) u.1 u.2 =
      (∑ u : Wire d, Y (i, j) u * A u.1 u.2) + ∑ u : Wire d, Y (i, j) u * B u.1 u.2
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    ext i j
    change ∑ u : Wire d, Y (i, j) u * (c • A) u.1 u.2 =
      c * ∑ u : Wire d, Y (i, j) u * A u.1 u.2
    rw [Finset.mul_sum]
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun u _ => mul_left_comm _ _ _)

theorem pairImage_commutator {d : ℕ} {Y : Operators (Wire d)}
    (hY : ∀ A, Commute Y (pairLieAction d A)) (A B : Operators (Fin d)) :
    pairImage Y (A * B - B * A) = A * pairImage Y B - pairImage Y B * A := by
  ext i j
  have he := congrArg (fun M : Operators (Wire d) => M.mulVec (fun u => B u.1 u.2) (i, j))
    (hY A).eq
  change ((Y * pairLieAction d A).mulVec (fun u => B u.1 u.2)) (i, j) =
    ((pairLieAction d A * Y).mulVec (fun u => B u.1 u.2)) (i, j) at he
  have hv : Y.mulVec (fun u => B u.1 u.2) = fun u => pairImage Y B u.1 u.2 := by
    funext ⟨a, b⟩
    rfl
  simp only [← Matrix.mulVec_mulVec, hv, pairLieAction_mulVec] at he
  exact he

theorem pairImage_apply_unit {d : ℕ} (Y : Operators (Wire d)) (i j a b : Fin d) :
    pairImage Y (matrixUnit i j) a b = Y (a, b) (i, j) := by
  change (∑ u : Wire d, Y (a, b) u * (matrixUnit i j) u.1 u.2) = _
  rw [Finset.sum_eq_single (i, j)]
  · simp [matrixUnit]
  · intro u _ hu
    rcases u with ⟨r, s⟩
    by_cases hr : r = i
    · subst r
      have hs : s ≠ j := fun he => hu (by rw [he])
      simp [matrixUnit, Matrix.single, hs, Ne.symm hs]
    · simp [matrixUnit, Matrix.single, hr, Ne.symm hr]
  · simp

theorem pairImage_offDiagonal {d : ℕ} {Y : Operators (Wire d)}
    (hY : ∀ A, Commute Y (pairLieAction d A)) (i j : Fin d) (hij : i ≠ j) :
    pairImage Y (matrixUnit i j) = Y (i, j) (i, j) • matrixUnit i j := by
  ext a b
  rw [pairImage_apply_unit]
  by_cases ha : a = i <;> by_cases hb : b = j
  · subst a b
    simp [matrixUnit, smul_eq_mul]
  · rw [pairCentralizer_offDiagonal hY hij (a, b) (fun he => hb (congrArg Prod.snd he))]
    simp [matrixUnit, Matrix.single, hb, Ne.symm hb]
  · rw [pairCentralizer_offDiagonal hY hij (a, b) (fun he => ha (congrArg Prod.fst he))]
    simp [matrixUnit, Matrix.single, ha, Ne.symm ha]
  · rw [pairCentralizer_offDiagonal hY hij (a, b) (fun he => ha (congrArg Prod.fst he))]
    simp [matrixUnit, Matrix.single, ha, Ne.symm ha]

end
end PC004582

#print axioms PC004582.pairImage_commutator
#print axioms PC004582.pairImage_offDiagonal

/- The centralizer on a mirror pair consists of the identity and the scalar projector. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix
open scoped BigOperators Matrix

private def rootScalar {d : ℕ} (Y : Operators (Wire d)) (i j : Fin d) : ℂ :=
  Y (i, j) (i, j)

private theorem pairImage_diagonalDifference {d : ℕ} {Y : Operators (Wire d)}
    (hY : ∀ A, Commute Y (pairLieAction d A)) (i j : Fin d) (hij : i ≠ j) :
    pairImage Y (matrixUnit i i - matrixUnit j j) =
      rootScalar Y i j • (matrixUnit i i - matrixUnit j j) := by
  have he := pairImage_commutator hY (matrixUnit j i) (matrixUnit i j)
  rw [matrixUnit_bracket_swap j i, pairImage_offDiagonal hY i j hij,
    Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, matrixUnit_bracket_swap] at he
  rw [← neg_sub (matrixUnit j j) (matrixUnit i i), map_neg, smul_neg, he]
  rfl

private theorem rootScalar_symm {d : ℕ} {Y : Operators (Wire d)}
    (hY : ∀ A, Commute Y (pairLieAction d A)) (i j : Fin d) (hij : i ≠ j) :
    rootScalar Y i j = rootScalar Y j i := by
  have he := pairImage_diagonalDifference hY j i hij.symm
  rw [← neg_sub (matrixUnit i i) (matrixUnit j j), map_neg, smul_neg,
    pairImage_diagonalDifference hY i j hij, neg_inj] at he
  have h := congrFun (congrFun he i) i
  simpa [matrixUnit, Matrix.single, hij, Ne.symm hij, smul_eq_mul] using h

private theorem rootScalar_row {d : ℕ} {Y : Operators (Wire d)}
    (hY : ∀ A, Commute Y (pairLieAction d A)) (i j k : Fin d)
    (hij : i ≠ j) (hik : i ≠ k) : rootScalar Y i j = rootScalar Y i k := by
  by_cases hjk : j = k
  · rw [hjk]
  have he : matrixUnit i i - matrixUnit k k =
      (matrixUnit i i - matrixUnit j j) + (matrixUnit j j - matrixUnit k k) := by abel
  have h := congrArg (pairImage Y) he
  rw [map_add, pairImage_diagonalDifference hY i k hik, pairImage_diagonalDifference hY i j hij,
    pairImage_diagonalDifference hY j k hjk] at h
  have hi := congrFun (congrFun h i) i
  simpa [matrixUnit, Matrix.single, hij, hik, Ne.symm hij, Ne.symm hik, smul_eq_mul] using hi.symm

private theorem rootScalar_constant {d : ℕ} {Y : Operators (Wire d)}
    (hY : ∀ A, Commute Y (pairLieAction d A)) (r s i j : Fin d) (hrs : r ≠ s) (hij : i ≠ j) :
    rootScalar Y i j = rootScalar Y r s := by
  by_cases hi : i = r
  · subst i
    exact rootScalar_row hY r j s hij hrs
  exact (rootScalar_row hY i j r hij hi).trans
    ((rootScalar_symm hY i r hi).trans (rootScalar_row hY r i s (Ne.symm hi) hrs))

private theorem pairImage_traceless {d : ℕ} {Y : Operators (Wire d)}
    (hY : ∀ A, Commute Y (pairLieAction d A)) (r s : Fin d) (hrs : r ≠ s)
    (B : Operators (Fin d)) (hB : B.trace = 0) : pairImage Y B = rootScalar Y r s • B := by
  let c := rootScalar Y r s
  let S := LinearMap.ker (pairImage Y - c • LinearMap.id)
  have hmem (A : Operators (Fin d)) : A ∈ S ↔ pairImage Y A = c • A := by
    change (pairImage Y A - c • A = 0) ↔ _
    exact sub_eq_zero
  have hclosed : LieClosedMatrices S := by
    intro A hA C hC
    rw [hmem, pairImage_commutator hY, (hmem C).mp hC, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  have hab (i j : Fin d) (hij : i ≠ j) : matrixUnit i j ∈ S := by
    rw [hmem, pairImage_offDiagonal hY i j hij]
    exact congrArg (fun z : ℂ => z • matrixUnit i j) (rootScalar_constant hY r s i j hrs hij)
  exact (hmem B).mp (mem_of_trace_zero_of_matrixUnits S hclosed r hab B hB)

private theorem pairImage_one {d : ℕ} {Y : Operators (Wire d)}
    (hY : ∀ A, Commute Y (pairLieAction d A)) :
    ∃ l : ℂ, pairImage Y 1 = l • 1 := by
  have hm := Matrix.mem_range_scalar_of_commute_single (M := pairImage Y 1) (by
    intro i j _
    have h := pairImage_commutator hY (matrixUnit i j) 1
    rw [mul_one, one_mul, sub_self, map_zero] at h
    exact sub_eq_zero.mp h.symm)
  obtain ⟨l, hl⟩ := hm
  refine ⟨l, hl.symm.trans ?_⟩
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]

theorem pairCentralizer_eq {d : ℕ} (hd : 2 ≤ d) {Y : Operators (Wire d)}
    (hY : ∀ A, Commute Y (pairLieAction d A)) :
    ∃ c b : ℂ, Y = c • (1 : Operators (Wire d)) + b • pairProjector d := by
  let r : Fin d := ⟨0, by omega⟩
  let s : Fin d := ⟨1, by omega⟩
  have hrs : r ≠ s := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let c := rootScalar Y r s
  obtain ⟨l, hl⟩ := pairImage_one hY
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hB (B : Operators (Fin d)) :
      pairImage Y B = c • B + ((l - c) * ((d : ℂ)⁻¹ * B.trace)) • 1 := by
    let t := (d : ℂ)⁻¹ * B.trace
    have ht : (B - t • (1 : Operators (Fin d))).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
      change B.trace - (((d : ℂ)⁻¹ * B.trace) * (d : ℂ)) = 0
      rw [mul_right_comm, inv_mul_cancel₀ hd0, one_mul, sub_self]
    have h := pairImage_traceless hY r s hrs _ ht
    rw [map_sub, map_smul, hl, smul_sub] at h
    rw [sub_eq_iff_eq_add.mp h, smul_smul, smul_smul, sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
    change c • B + (t * l - c * t) • (1 : Operators (Fin d)) = c • B + ((l - c) * t) • 1
    rw [show t * l - c * t = (l - c) * t by ring]
  refine ⟨c, l - c, ?_⟩
  ext ⟨a, b⟩ ⟨i, j⟩
  rw [← pairImage_apply_unit Y i j a b, hB]
  have ht : (matrixUnit i j).trace = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true, matrixUnit, Matrix.trace_single_eq_same]
    · rw [ite_eq_right hij, matrixUnit, Matrix.trace_single_eq_of_ne i j 1 hij]
  rw [ht]
  by_cases hab : a = b <;> by_cases hij : i = j <;> by_cases hai : a = i <;> by_cases hbj : b = j <;>
    simp [pairProjector, pairKet, Matrix.vecMulVec, matrixUnit, Matrix.single, Matrix.one_apply,
      hab, hij, hai, hbj, smul_eq_mul, eq_comm (a := i), eq_comm (a := j)] <;> grind

end
end PC004582

#print axioms PC004582.pairCentralizer_eq

/- Tensoring the single-pair centralizer over all mirror positions. -/
namespace PC004582

noncomputable section

open PhysicsCommons.DualUnitary Matrix MeasureTheory
open scoped BigOperators Matrix Classical

private def PairSliceFactors {d n : ℕ} (X : Operators (PairLabels d (n + 1))) : Prop :=
  ∀ i : Fin (n + 1), ∀ a b, ∃ c e : ℂ,
    pairSlice i X a b = c • (1 : Operators (Wire d)) + e • pairProjector d

private def headSample {d n : ℕ} (X : Operators (PairLabels d (n + 1))) (u v : Wire d) :
    Operators (PairLabels d n) :=
  fun a b => X (Fin.cons u a) (Fin.cons v b)

private theorem headSample_factors {d n : ℕ} {X : Operators (PairLabels d (n + 2))}
    (hX : PairSliceFactors X) (u v : Wire d) (z : ℂ) :
    PairSliceFactors (z • headSample X u v) := by
  intro i a b
  obtain ⟨c, e, he⟩ := hX i.succ (Fin.cons u a) (Fin.cons v b)
  refine ⟨z * c, z * e, ?_⟩
  ext r s
  have h := congrFun (congrFun he r) s
  simp only [pairSlice, Fin.insertNth_succ_cons] at h
  simp only [pairSlice, Matrix.smul_apply, headSample, Matrix.add_apply, smul_eq_mul] at h ⊢
  rw [h]
  ring

private def headTensor {d n : ℕ} (W : Operators (Wire d)) :
    Operators (PairLabels d n) →ₗ[ℂ] Operators (PairLabels d (n + 1)) where
  toFun X p q := W (p 0) (q 0) * X (Fin.tail p) (Fin.tail q)
  map_add' X Y := by
    ext i j
    change W (i 0) (j 0) * (X + Y) (Fin.tail i) (Fin.tail j) =
      W (i 0) (j 0) * X (Fin.tail i) (Fin.tail j) +
        W (i 0) (j 0) * Y (Fin.tail i) (Fin.tail j)
    simp only [Matrix.add_apply, mul_add]
  map_smul' c X := by
    ext i j
    change W (i 0) (j 0) * (c • X) (Fin.tail i) (Fin.tail j) =
      c * (W (i 0) (j 0) * X (Fin.tail i) (Fin.tail j))
    simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm]

private def headSupport {n : ℕ} (chooseHead : Bool) (S : Finset (Fin n)) :
    Finset (Fin (n + 1)) :=
  if chooseHead then insert 0 (S.map (Fin.succEmb n)) else S.map (Fin.succEmb n)

private theorem headTensor_pairingProduct {d n : ℕ} (chooseHead : Bool) (S : Finset (Fin n)) :
    headTensor (if chooseHead then pairProjector d else 1) (pairingProduct S) =
      pairingProduct (headSupport chooseHead S) := by
  ext p q
  change (if chooseHead then pairProjector d else 1) (p 0) (q 0) *
    (∏ j, echoFactor S (Fin.tail p) (Fin.tail q) j) =
    ∏ j, echoFactor (headSupport chooseHead S) p q j
  rw [Fin.prod_univ_succ]
  have htail (j : Fin n) :
      echoFactor (headSupport chooseHead S) p q j.succ =
        echoFactor S (Fin.tail p) (Fin.tail q) j := by
    cases chooseHead <;> simp [headSupport, echoFactor, Fin.tail, Finset.mem_map] <;>
      split_ifs <;> simp_all <;> grind
  rw [show (∏ j, echoFactor (headSupport chooseHead S) p q j.succ) =
    ∏ j, echoFactor S (Fin.tail p) (Fin.tail q) j from Finset.prod_congr rfl (fun j _ => htail j)]
  cases chooseHead
  · simp [headSupport, echoFactor, Matrix.one_apply, Finset.mem_map]
  · by_cases hp : (p 0).1 = (p 0).2 <;> by_cases hq : (q 0).1 = (q 0).2 <;>
      simp [headSupport, echoFactor, pairProjector, pairKet, Matrix.vecMulVec, smul_eq_mul, hp, hq]

private def pairingSpan (d n : ℕ) : Submodule ℂ (Operators (PairLabels d n)) :=
  Submodule.span ℂ (Set.range (pairingProduct (d := d) (x := n)))

private theorem headTensor_mem_pairingSpan {d n : ℕ} (chooseHead : Bool)
    {X : Operators (PairLabels d n)} (hX : X ∈ pairingSpan d n) :
    headTensor (if chooseHead then pairProjector d else 1) X ∈ pairingSpan d (n + 1) := by
  let L := headTensor (if chooseHead then pairProjector d else 1) (n := n)
  have h : pairingSpan d n ≤ (pairingSpan d (n + 1)).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨S, rfl⟩
    change L (pairingProduct S) ∈ pairingSpan d (n + 1)
    rw [show L (pairingProduct S) = pairingProduct (headSupport chooseHead S) from
      headTensor_pairingProduct chooseHead S]
    exact Submodule.subset_span ⟨_, rfl⟩
  exact h hX

private theorem headTensor_decomposition {d n : ℕ} {X : Operators (PairLabels d (n + 1))}
    (hd : 2 ≤ d) (hX : PairSliceFactors X) :
    ∃ u v w : Wire d, X = headTensor 1 (headSample X u u) +
      headTensor (pairProjector d) ((d : ℂ) • headSample X v w) := by
  let r : Fin d := ⟨0, by omega⟩
  let s : Fin d := ⟨1, by omega⟩
  have hrs : r ≠ s := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  refine ⟨(r, s), (r, r), (s, s), ?_⟩
  ext p q
  obtain ⟨c, e, he⟩ := hX 0 (Fin.tail p) (Fin.tail q)
  have h (u v : Wire d) := congrFun (congrFun he u) v
  simp only [pairSlice, Fin.insertNth_zero', Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul] at h
  have hc : headSample X (r, s) (r, s) (Fin.tail p) (Fin.tail q) = c := by
    simpa [headSample, pairProjector, pairKet, Matrix.vecMulVec, Matrix.smul_apply,
      Matrix.one_apply, hrs, smul_eq_mul] using h (r, s) (r, s)
  have he' : ((d : ℂ) • headSample X (r, r) (s, s)) (Fin.tail p) (Fin.tail q) = e := by
    have hb : headSample X (r, r) (s, s) (Fin.tail p) (Fin.tail q) = e * (d : ℂ)⁻¹ := by
      simpa [headSample, pairProjector, pairKet, Matrix.vecMulVec, Matrix.smul_apply,
        Matrix.one_apply, hrs, smul_eq_mul] using h (r, r) (s, s)
    rw [Matrix.smul_apply, smul_eq_mul, hb, mul_left_comm, mul_inv_cancel₀ hd0, mul_one]
  have hentry := h (p 0) (q 0)
  rw [Fin.cons_self_tail, Fin.cons_self_tail] at hentry
  change X p q = (1 : Operators (Wire d)) (p 0) (q 0) *
    headSample X (r, s) (r, s) (Fin.tail p) (Fin.tail q) +
      pairProjector d (p 0) (q 0) *
        ((d : ℂ) • headSample X (r, r) (s, s)) (Fin.tail p) (Fin.tail q)
  rw [hc, he', hentry, mul_comm ((1 : Operators (Wire d)) (p 0) (q 0)), mul_comm (pairProjector d (p 0) (q 0))]

private theorem mem_pairingSpan_of_slices {d n : ℕ} (hd : 2 ≤ d)
    (X : Operators (PairLabels d n))
    (hX : ∀ m (h : n = m + 1), PairSliceFactors (h ▸ X)) :
    X ∈ pairingSpan d n := by
  induction n with
  | zero =>
    let a : PairLabels d 0 := Fin.elim0
    have he : X = X a a • pairingProduct ∅ := by
      ext b c
      rw [show b = a from Subsingleton.elim _ _, show c = a from Subsingleton.elim _ _]
      simp [pairingProduct, Matrix.smul_apply, smul_eq_mul]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | succ n ih =>
    have hfaces : PairSliceFactors X := hX n rfl
    obtain ⟨u, v, w, he⟩ := headTensor_decomposition hd hfaces
    have hu : headSample X u u ∈ pairingSpan d n := ih _ (by
      intro m h
      subst n
      simpa using headSample_factors (hX (m + 1) rfl) u u 1)
    have hvw : (d : ℂ) • headSample X v w ∈ pairingSpan d n := ih _ (by
      intro m h
      subst n
      exact headSample_factors (hX (m + 1) rfl) v w (d : ℂ))
    rw [he]
    exact Submodule.add_mem _ (headTensor_mem_pairingSpan false hu) (headTensor_mem_pairingSpan true hvw)

theorem localCommutantExpansion_of_generatesTraceless {d : ℕ} (hd : 2 ≤ d) (Q : LocalUnitary d)
    (hQ : GeneratesTraceless (pairSpin d) (sandwich Q.val (pairSpin d))) :
    LocalCommutantExpansion Q := by
  intro n X hX
  have hspan := mem_pairingSpan_of_slices hd X (by
    intro m h
    subst n
    intro i a b
    apply pairCentralizer_eq hd
    intro A
    exact commute_pairSlice i a b
      (commute_actedPair_of_generatesTraceless (by omega) i X Q hQ (hX i).1 (hX i).2 A))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hspan
  exact ⟨c, hc.symm⟩

end
end PC004582

#print axioms PC004582.localCommutantExpansion_of_generatesTraceless

open PhysicsCommons.DualUnitary in
/-- One draw of a clean gate has the claimed peripheral eigenspaces at every width. -/
theorem dual_unitary_peripheral_eigenvectors_ae (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ p ∂parameterMeasure d, ∀ (x : ℕ), 1 ≤ x →
      hasOnlyPairingEigenvectors (transferMatrix (x := x) .row (familyGate p)) ∧
      hasOnlyPairingEigenvectors (transferMatrix (x := x) .column (familyGate p)) := by
  refine PC004582.peripheral_eigenvectors_ae_of_commutant d hd ?_
  exact (PC004582.haar_ae_generatesTraceless_spin d (by omega)).mono
    (fun Q hQ => PC004582.localCommutantExpansion_of_generatesTraceless hd Q hQ)

#print axioms dual_unitary_peripheral_eigenvectors_ae
