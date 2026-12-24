module
public import ChaosF.Section4.Proofs.FreeForestMoment
public import ChaosF.Section4.Proofs.FreeForestWitness
public import ChaosF.Section3.Proofs.GroupOmit
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

def freeValid {k : ℕ} (m : ℕ) (p : Fin k → Fin k) : Prop :=
  ((univ.filter fun i => p i=i).card)*(m+1) ≤ k ∧
    ∃ rank : Fin k → ℕ, ∀ i, p i≠i → rank (p i)<rank i

noncomputable def freeIndex {N : ℕ} (S : Finset (Fin N)) : Fin S.card ≃ S :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card S = S.card)).symm

def freeSubsetEvent {α : Type*} {N : ℕ} (E : α → α → Prop) (m : ℕ) (S : Finset (Fin N)) :
    Set (Fin N → α) :=
  {Z | ∃ p : Fin S.card → Fin S.card, freeValid m p ∧
    (fun i => Z (freeIndex S i).val) ∈ freeForestEvent E p}

theorem free_subset_meas {α : Type*} [MeasurableSpace α] {N : ℕ} (E : α → α → Prop)
    (hE : MeasurableSet {q : α × α | E q.1 q.2}) (m : ℕ) (S : Finset (Fin N)) :
    MeasurableSet (freeSubsetEvent E m S) := by
  let A := fun p : Fin S.card → Fin S.card =>
    if freeValid m p then (fun Z : Fin N → α => fun i => Z (freeIndex S i).val) ⁻¹' freeForestEvent E p else ∅
  have he : freeSubsetEvent E m S = ⋃ p,A p := by
    ext Z
    simp only [freeSubsetEvent,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨p,hp,hZ⟩; exact ⟨p,by simpa [A,hp] using hZ⟩
    · rintro ⟨p,hp⟩
      by_cases hv : freeValid m p
      · exact ⟨p,hv,by simpa [A,hv] using hp⟩
      · simp [A,hv] at hp
  rw [he]
  apply MeasurableSet.iUnion
  intro p
  unfold A
  split_ifs
  · exact (free_forest_event_meas E hE p).preimage (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  · exact MeasurableSet.empty

theorem free_subset_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 1 ≤ N) (E : α → α → Prop)
    (hE : MeasurableSet {q : α × α | E q.1 q.2}) (m : ℕ) (b c : ℝ) (hb : 0 < b)
    (hc : b*(1-1/(m+1:ℝ)) ≥ c)
    (hmean : ∀ x, μ {y | E x y} ≤ ENNReal.ofReal ((N:ℝ)^(-b))) (S : Finset (Fin N)) :
    (Measure.pi fun _ : Fin N => μ) (freeSubsetEvent E m S) ≤
      ENNReal.ofReal ((S.card:ℝ)^S.card*((N:ℝ)^(-c))^S.card) := by
  classical
  let k := S.card
  let P := Measure.pi fun _ : Fin N => μ
  let A := fun p : Fin k → Fin k =>
    if freeValid m p then (fun Z : Fin N → α => fun i => Z (freeIndex S i).val) ⁻¹' freeForestEvent E p else ∅
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0:ℝ) < N := by linarith
  have hA (p : Fin k → Fin k) : P (A p) ≤ ENNReal.ofReal (((N:ℝ)^(-c))^k) := by
    by_cases hv : freeValid m p
    · unfold A
      rw [if_pos hv,go_marginal μ (fun i => (freeIndex S i).val)
        (fun i j he => (freeIndex S).injective (Subtype.ext he)) _ (free_forest_event_meas E hE p)]
      obtain ⟨hcount,r,hr⟩ := hv
      have hh := free_forest_moment μ E hE (ENNReal.ofReal ((N:ℝ)^(-b))) hmean p r hr
      have hcards := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun i => p i=i)
      simp only [card_univ,Fintype.card_fin] at hcards
      let nroot := (univ.filter fun i : Fin k => p i=i).card
      let nedge := (univ.filter fun i : Fin k => p i≠i).card
      have hcount' : (nroot:ℝ)*(m+1) ≤ k := by exact_mod_cast hcount
      have hs : (nroot:ℝ)+nedge=k := by exact_mod_cast hcards
      have hroot : (nroot:ℝ) ≤ k/(m+1) := (le_div_iff₀ (by positivity)).mpr hcount'
      have hedge : (k:ℝ)*(1-1/(m+1)) ≤ nedge := by
        calc
          _ = (k:ℝ)-k/(m+1) := by ring
          _ ≤ _ := by linarith
      have hexp : -b*(nedge:ℝ) ≤ -c*k := by
        have h₁ := mul_le_mul_of_nonneg_left hedge hb.le
        have h₂ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k)
        nlinarith
      refine hh.trans ?_
      rw [←ENNReal.ofReal_pow (by positivity),←Real.rpow_mul_natCast h0.le,←Real.rpow_mul_natCast h0.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h1 hexp)
    · simp [A,hv]
  have he : freeSubsetEvent E m S = ⋃ p,A p := by
    ext Z
    simp only [freeSubsetEvent,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨p,hp,hZ⟩; exact ⟨p,by simpa [A,hp] using hZ⟩
    · rintro ⟨p,hp⟩
      by_cases hv : freeValid m p
      · exact ⟨p,hv,by simpa [A,hv] using hp⟩
      · simp [A,hv] at hp
  rw [he]
  calc
    _ ≤ ∑ p, P (A p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : Fin k → Fin k, ENNReal.ofReal (((N:ℝ)^(-c))^k) := sum_le_sum fun p _ => hA p
    _ = _ := by
      simp only [sum_const,Fintype.card_fun,Fintype.card_fin,card_univ,nsmul_eq_mul,Nat.cast_pow]
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]

/-- Cayley-type overcount without a factorial loss: choose the k labels
and encode the forest by a parent function on that fixed set. -/
theorem free_count_scalar (N k : ℕ) :
    ((N.choose k:ℕ):ℝ)*(k:ℝ)^k ≤ (Real.exp 1*N)^k := by
  have hfac : (0:ℝ) < k.factorial := by positivity
  calc
    _ ≤ ((N:ℝ)^k/k.factorial)*(k:ℝ)^k := mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k N) (by positivity)
    _ = (N:ℝ)^k*((k:ℝ)^k/k.factorial) := by ring
    _ ≤ (N:ℝ)^k*Real.exp k := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg k) k) (by positivity)
    _ = _ := by rw [mul_pow,←Real.exp_natCast_mul,mul_one, mul_comm]

end ChaosF.Proofs
