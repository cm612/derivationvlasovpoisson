module
public import ChaosF.Level1.Proofs.CoverBernstein
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set CoulombCutoff
open scoped ENNReal

noncomputable def cover_dir (d : Fin 3 × Bool) : Pos →L[ℝ] ℝ :=
  if d.2 then EuclideanSpace.proj d.1 else -(EuclideanSpace.proj d.1)

theorem cover_dir_abs (d : Fin 3 × Bool) (v : Pos) : |cover_dir d v|≤‖v‖ := by
  have h := PiLp.norm_apply_le v d.1
  rw [Real.norm_eq_abs] at h
  unfold cover_dir
  split_ifs <;> simpa using h

theorem cover_dir_exists (v : Pos) : ∃ d : Fin 3×Bool,‖v‖/3≤cover_dir d v := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3=>|v.ofLp j|)
    ⟨0,Finset.mem_univ _⟩
  have hnorm : ‖v‖≤|v.ofLp 0|+|v.ofLp 1|+|v.ofLp 2| := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
    simp only [Real.norm_eq_abs,sq_abs]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith [abs_nonneg (v.ofLp 0),abs_nonneg (v.ofLp 1),abs_nonneg (v.ofLp 2),
      sq_abs (v.ofLp 0),sq_abs (v.ofLp 1),sq_abs (v.ofLp 2),
      mul_nonneg (abs_nonneg (v.ofLp 0)) (abs_nonneg (v.ofLp 1)),
      mul_nonneg (abs_nonneg (v.ofLp 0)) (abs_nonneg (v.ofLp 2)),
      mul_nonneg (abs_nonneg (v.ofLp 1)) (abs_nonneg (v.ofLp 2))]
  have hh : ‖v‖/3≤|v.ofLp j| := by linarith [hj 0 (Finset.mem_univ _),hj 1 (Finset.mem_univ _),hj 2 (Finset.mem_univ _)]
  by_cases h : 0≤v.ofLp j
  · refine ⟨(j,true),?_⟩
    simpa [cover_dir,abs_of_nonneg h] using hh
  · refine ⟨(j,false),?_⟩
    simpa [cover_dir,abs_of_neg (not_le.mp h)] using hh

/-- A maximal separated finite subfamily yields the required covering. -/
theorem cover_or_tuple {Γ : Type*} [Fintype Γ] (pos : Γ→Pos) (Bad : Finset Γ) (n : ℕ)
    (r : ℝ) (hr : 0 < r)
    (hno : ¬∃ M⊆Bad,M.card < n∧∀ k∈Bad,∃ b∈M,‖pos k-pos b‖≤r) :
    ∃ i : Fin n → Γ, (∀ k l : Fin n, k ≠ l → r < ‖pos (i k) - pos (i l)‖) ∧ ∀ k, i k ∈ Bad := by
  classical
  let P := Bad.powerset.filter (fun A=>∀ a∈A,∀ b∈A,a ≠ b → r < ‖pos a-pos b‖)
  have hP : (∅ : Finset Γ)∈P := by simp [P]
  obtain ⟨M,hMP,hmax⟩ := Finset.exists_max_image P Finset.card ⟨∅,hP⟩
  have hMsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hMP).1
  have hMsep := (Finset.mem_filter.mp hMP).2
  have hcov : ∀ k∈Bad,∃ b∈M,‖pos k-pos b‖≤r := by
    intro k hk
    by_contra! hc
    have hkM : k∉M := by intro h;have := hc k h;simp at this;linarith
    have hh : insert k M∈P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hk hMsub),?_⟩
      intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl|ha <;> rcases hb with rfl|hb
      · exact (hab rfl).elim
      · exact hc b hb
      · rw [norm_sub_rev];exact hc a ha
      · exact hMsep a ha b hb hab
    have h := hmax (insert k M) hh
    rw [Finset.card_insert_of_notMem hkM] at h
    omega
  have hcard : n≤M.card := le_of_not_gt (fun h=>hno ⟨M,hMsub,h,hcov⟩)
  obtain ⟨T,hTM,hT⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin n≃T := Fintype.equivOfCardEq (by simp [hT])
  let i (k : Fin n) : Γ := (e k).val
  have hinj : Function.Injective i := Subtype.val_injective.comp e.injective
  refine ⟨i,fun k l hkl=>?_,fun k=>hMsub (hTM (e k).property)⟩
  exact hMsep _ (hTM (e k).property) _ (hTM (e l).property) (hinj.ne hkl)

noncomputable def cover_scalar {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) (a : Fin n→α→Pos) (d : Fin n→Fin 3×Bool) (z : α) : ℝ :=
  ∑ i,cover_dir (d i) (a i z - ∫ w,a i w ∂μ)

/-- Locality and separation imply that only one summand is active at each
source. This is the common pointwise/variance estimate for both cover bounds. -/
theorem cover_scalar_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} (a : Fin n→α→Pos) (d : Fin n→Fin 3×Bool)
    (ha : ∀ i,Measurable (a i)) (b M : ℝ) (hb : 0≤b)
    (hbd : ∀ i z,‖a i z‖≤b)
    (hdis : ∀ z i j,i≠j→a i z=0∨a j z=0)
    (hm : ∑ i,‖∫ w,a i w ∂μ‖≤M) :
    Measurable (cover_scalar μ a d) ∧ (∫ z,cover_scalar μ a d z ∂μ=0) ∧
    (∀ z,|cover_scalar μ a d z|≤b+M) ∧
    ∫ z,(cover_scalar μ a d z)^2 ∂μ≤∑ i,∫ z,‖a i z‖^2 ∂μ := by
  classical
  let g (z : α) := ∑ i,cover_dir (d i) (a i z)
  let m := ∑ i,cover_dir (d i) (∫ w,a i w ∂μ)
  have he (z : α) : cover_scalar μ a d z=g z-m := by
    unfold cover_scalar g m
    simp_rw [map_sub,Finset.sum_sub_distrib]
  have hgm : Measurable g := Finset.measurable_sum _ fun i _=>(cover_dir (d i)).continuous.measurable.comp (ha i)
  have hg (z : α) : |g z|≤b ∧ (g z)^2≤∑ i,‖a i z‖^2 := by
    by_cases h : ∃ i,a i z≠0
    · obtain ⟨i,hi⟩ := h
      have hzero (j : Fin n) (hj : j≠i) : a j z=0 := (hdis z i j hj.symm).resolve_left hi
      have heq : g z=cover_dir (d i) (a i z) := by
        unfold g
        rw [Finset.sum_eq_single i]
        · intro j _ hj;rw [hzero j hj,map_zero]
        · simp
      rw [heq]
      have hh := cover_dir_abs (d i) (a i z)
      refine ⟨hh.trans (hbd i z),?_⟩
      calc _≤‖a i z‖^2 := by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hh 2
        _≤_ := Finset.single_le_sum (f:=fun j=>‖a j z‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
    · push_neg at h
      simp [g,h,hb]
  have hai (i : Fin n) : Integrable (a i) μ := Integrable.of_bound (ha i).aestronglyMeasurable b
    (Filter.Eventually.of_forall (hbd i))
  have hai2 (i : Fin n) : Integrable (fun z=>‖a i z‖^2) μ :=
    Integrable.of_bound ((ha i).norm.pow_const 2).aestronglyMeasurable (b^2)
      (Filter.Eventually.of_forall fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) (hbd i z) 2)
  have hgi : Integrable g μ := Integrable.of_bound hgm.aestronglyMeasurable b
    (Filter.Eventually.of_forall fun z=>by simpa [Real.norm_eq_abs] using (hg z).1)
  have hg2 : Integrable (fun z=>(g z)^2) μ :=
    Integrable.of_bound (hgm.pow_const 2).aestronglyMeasurable (b^2)
      (Filter.Eventually.of_forall fun z=>by rw [Real.norm_eq_abs,abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hg z).1 2)
  have him : ∫ z,g z ∂μ=m := by
    unfold g m
    rw [integral_finsetSum _ (fun i _=>(cover_dir (d i)).integrable_comp (hai i))]
    exact Finset.sum_congr rfl fun i _=>((cover_dir (d i)).integral_comp_comm (hai i))
  have hmb : |m|≤M := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _=>cover_dir_abs (d i) _).trans hm)
  refine ⟨?_,?_,?_,?_⟩
  · rw [show cover_scalar μ a d=fun z=>g z-m from funext he];exact hgm.sub measurable_const
  · simp_rw [he]
    rw [integral_sub hgi (integrable_const _),him]
    simp
  · intro z;rw [he]
    exact (abs_sub _ _).trans (add_le_add (hg z).1 hmb)
  · have hsumI : Integrable (fun z=>∑ i,‖a i z‖^2) μ :=
      integrable_finsetSum _ fun i _=>hai2 i
    have hvar : ∫ z,(g z)^2 ∂μ≤∑ i,∫ z,‖a i z‖^2 ∂μ := by
      have hh := integral_mono hg2 hsumI (fun z=>(hg z).2)
      rw [integral_finsetSum _ (fun i _=>hai2 i)] at hh
      exact hh
    simp_rw [he]
    have heq : (fun z=>(g z-m)^2)=fun z=>(g z)^2-2*m*g z+m^2 := by funext z;ring
    have hI : Integrable (fun z=>(g z)^2-2*m*g z) μ := hg2.sub (hgi.const_mul (2*m))
    rw [heq,integral_add hI (integrable_const (m^2)),
      integral_sub hg2 (hgi.const_mul (2*m)),integral_const_mul,him]
    simp
    nlinarith [sq_nonneg m]

end ChaosF.Proofs
