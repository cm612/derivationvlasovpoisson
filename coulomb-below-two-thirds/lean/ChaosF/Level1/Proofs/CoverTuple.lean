module
public import ChaosF.Level1.Proofs.CoverCore
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set CoulombCutoff
open scoped ENNReal

theorem cover_scalar_measurable_joint {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ]
    (a : (Fin N→α)→Fin n→α→Pos) (d : Fin n→Fin 3×Bool)
    (ha : ∀ i,Measurable (fun p : (Fin N→α)×α=>a p.1 i p.2)) :
    Measurable (fun p : (Fin N→α)×α=>cover_scalar μ (a p.1) d p.2) := by
  unfold cover_scalar
  apply Finset.measurable_sum
  intro i _
  apply (cover_dir (d i)).continuous.measurable.comp
  apply (ha i).sub
  have hm : Measurable (fun Z : Fin N→α=>∫ w,a Z i w ∂μ) :=
    (ha i).stronglyMeasurable.integral_prod_right'.measurable
  exact hm.comp measurable_fst

/-- Exact common conditional tail for a tuple of separated probes. Outside G
the summand is replaced by zero; G and the probes are frozen on the fibre. -/
theorem cover_tuple_tail {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ] (J : Finset (Fin N))
    (a : (Fin N→α)→Fin n→α→Pos) (d : Fin n→Fin 3×Bool) (G : Set (Fin N→α))
    (hG : MeasurableSet G) (ha : ∀ i,Measurable (fun p : (Fin N→α)×α=>a p.1 i p.2))
    (hdep : ∀ Z Z' : Fin N→α,(∀ j,j∉J→Z j=Z' j)→a Z=a Z' ∧ (Z∈G↔Z'∈G))
    (b M v t : ℝ) (hb : 0≤b) (hbM : 0<b+M) (hv : 0≤v) (ht : 0<t)
    (hbd : ∀ Z∈G,∀ i z,‖a Z i z‖≤b)
    (hdis : ∀ Z∈G,∀ z i j,i≠j→a Z i z=0∨a Z j z=0)
    (hm : ∀ Z∈G,∑ i,‖∫ w,a Z i w ∂μ‖≤M)
    (hvar : ∀ Z∈G,(N:ℝ)*(∑ i,∫ z,‖a Z i z‖^2 ∂μ)≤v) :
    (Measure.pi fun _ : Fin N=>μ)
      {Z|Z∈G∧Real.sqrt (2*v*t)+2/3*(b+M)*t≤∑ j∈J,cover_scalar μ (a Z) d (Z j)}
      ≤ENNReal.ofReal (Real.exp (-t)) := by
  classical
  let f (Z : Fin N→α) (z : α) := if Z∈G then cover_scalar μ (a Z) d z else 0
  have hf : Measurable (Function.uncurry f) := by
    apply Measurable.ite (measurable_fst hG)
      (cover_scalar_measurable_joint μ a d ha) measurable_const
  have hfd : ∀ Z Z' : Fin N→α,(∀ j,j∉J→Z j=Z' j)→f Z=f Z' := by
    intro Z Z' he
    obtain ⟨hh,hg⟩ := hdep Z Z' he
    funext z
    simp [f,hh,hg]
  have hh (Z : Fin N→α) (hz : Z∈G) :=
    cover_scalar_bounds μ (a Z) d (fun i=>(ha i).comp (measurable_const.prodMk measurable_id))
      b M hb (hbd Z hz) (hdis Z hz) (hm Z hz)
  have hfc (Z : Fin N→α) : ∫ z,f Z z ∂μ=0 := by
    by_cases h : Z∈G
    · simpa [f,h] using (hh Z h).2.1
    · simp [f,h]
  have hfb (Z : Fin N→α) (z : α) : |f Z z|≤b+M := by
    by_cases h : Z∈G
    · simpa [f,h] using (hh Z h).2.2.1 z
    · simp [f,h,hbM.le]
  have hfv (Z : Fin N→α) : (J.card:ℝ)*∫ z,(f Z z)^2 ∂μ≤v := by
    by_cases h : Z∈G
    · simp only [f,if_pos h]
      have h0 : 0≤∫ z,(cover_scalar μ (a Z) d z)^2 ∂μ := integral_nonneg fun _=>sq_nonneg _
      have hc : (J.card:ℝ)≤N := by exact_mod_cast (show J.card≤N by simpa using Finset.card_le_univ J)
      calc _≤(N:ℝ)*∫ z,(cover_scalar μ (a Z) d z)^2 ∂μ := mul_le_mul_of_nonneg_right hc h0
        _≤(N:ℝ)*(∑ i,∫ z,‖a Z i z‖^2 ∂μ) :=
          mul_le_mul_of_nonneg_left (hh Z h).2.2.2 (Nat.cast_nonneg _)
        _≤v := hvar Z h
    · simp [f,h,hv]
  refine (measure_mono ?_).trans (cover_conditional_tail μ J f hf hfd (b+M) v t hbM hv ht hfc hfb hfv)
  rintro Z ⟨hZ,h⟩
  simpa [f,hZ] using h

/-- A tuple and signed-coordinate assignment costs at most (6 |Γ|)^n. -/
theorem cover_count_union {Ω Γ : Type*} [MeasurableSpace Ω] [Fintype Γ]
    (P : Measure Ω) {n : ℕ} (lam : ℝ) (E : (Fin n→Γ)→(Fin n→Fin 3×Bool)→Set Ω)
    (A : Set Ω) (hsub : A⊆⋃ i,⋃ d,E i d)
    (hE : ∀ i d,P (E i d)≤ENNReal.ofReal (Real.exp (-(n*lam)))) :
    P A≤ENNReal.ofReal (6*(6*(Fintype.card Γ:ℝ))^n*Real.exp (-(n*lam))) := by
  classical
  calc P A≤P (⋃ i,⋃ d,E i d) := measure_mono hsub
    _≤∑ i,P (⋃ d,E i d) := measure_iUnion_fintype_le _ _
    _≤∑ i,∑ d,P (E i d) := Finset.sum_le_sum fun i _=>measure_iUnion_fintype_le _ _
    _≤∑ _i : Fin n→Γ,∑ _d : Fin n→Fin 3×Bool,ENNReal.ofReal (Real.exp (-(n*lam))) :=
      Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun d _=>hE i d
    _=ENNReal.ofReal ((6*(Fintype.card Γ:ℝ))^n*Real.exp (-(n*lam))) := by
      rw [←ENNReal.ofReal_sum_of_nonneg]
      · simp [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, mul_pow, mul_assoc,mul_comm,mul_left_comm]
      · intro i _
        positivity
    _≤_ := by apply ENNReal.ofReal_le_ofReal; nlinarith [show 0≤(6*(Fintype.card Γ:ℝ))^n*Real.exp (-(n*lam)) by positivity]

theorem cover_threshold_scale (n : ℕ) (σ lam b Q : ℝ) (hσ : 0≤σ) (hlam : 0≤lam)
    (hQ : 2/3*b≤Q) :
    Real.sqrt (2*((n:ℝ)*σ)*((n:ℝ)*lam))+2/3*b*((n:ℝ)*lam)≤
      (n:ℝ)*(Real.sqrt (2*σ*lam)+Q*lam) := by
  have he : Real.sqrt (2*((n:ℝ)*σ)*((n:ℝ)*lam))=(n:ℝ)*Real.sqrt (2*σ*lam) := by
    rw [show 2*((n:ℝ)*σ)*((n:ℝ)*lam)=((n:ℝ)^2)*(2*σ*lam) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right hQ (show 0≤(n:ℝ)*lam by positivity)]

/-- If all row vectors are longer than three times the threshold then
one signed-coordinate assignment has its scalar sum above n times threshold. -/
theorem cover_choose_directions {n : ℕ} (row : Fin n→Pos) (R : ℝ)
    (h : ∀ i,3*R<‖row i‖) :
    ∃ d : Fin n→Fin 3×Bool,(n:ℝ)*R≤∑ i,cover_dir (d i) (row i) := by
  choose d hd using fun i=>cover_dir_exists (row i)
  refine ⟨d,?_⟩
  calc _=∑ _i : Fin n,R := by simp
    _≤_ := Finset.sum_le_sum fun i _=>by linarith [h i,hd i]

theorem cover_scalar_row_sum {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ : Measure α) (a : Fin n→α→Pos) (d : Fin n→Fin 3×Bool)
    (J : Finset (Fin N)) (Z : Fin N→α) :
    ∑ i,cover_dir (d i) (∑ j∈J,(a i (Z j)-∫ w,a i w ∂μ))=
      ∑ j∈J,cover_scalar μ a d (Z j) := by
  simp_rw [map_sum,cover_scalar]
  rw [Finset.sum_comm]

end ChaosF.Proofs
