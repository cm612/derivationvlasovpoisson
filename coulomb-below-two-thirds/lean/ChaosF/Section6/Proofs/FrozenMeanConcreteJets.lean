module
public import ChaosF.Section6.Proofs.FrozenMeanTangentBounds
public import ChaosF.Section6.Proofs.FrozenMeanActualModel
public import ChaosF.Section6.Proofs.FrozenMeanReferenceJets

@[expose] public section
namespace ChaosF.S6
open Set ChaosF.Proofs

/-- Choose a fixed auxiliary lag from the padding, uniformly in the
coarse mark. The reference and composed field have second-derivative
bounds of size (O(R^2)) after offset normalization. -/
theorem frozen_concrete_reference_field_jets (T pad Cf cf : ℝ) (hpad : 0<pad) (hCf : 0≤Cf) :
    ∃ H : ℝ, 1≤H ∧ ∀ {F : Pred} {N : ℕ} {s : ℝ} {P : Prof} {Bs : ℕ → ℝ},
      F.Setup s P Bs T pad Cf cf N → scTau N ≤ min 1 (pad/2) →
      ∀ z : Phase, ∀ u∈Icc s F.θ,
      let X := frozenLeftPath F (N:=N) s z u
      let E := fun x => ChaosF.E F.E.f u (X x)
      ContDiff ℝ 2 X ∧ ContDiff ℝ 2 E ∧
        (∀ x, ‖iteratedFDeriv ℝ 2 X x‖≤H*scRf N^2) ∧
        (∀ x, ‖iteratedFDeriv ℝ 2 E x‖≤H*scRf N^2) := by
  let v := min 1 (pad/2)
  have hv : 0<v := lt_min zero_lt_one (by positivity)
  have hv₁ : v≤1 := min_le_left _ _
  have hvp : v≤pad/2 := min_le_right _ _
  obtain ⟨B,hB,hRjet⟩ := frozen_reference_jets Cf hCf
  let Q : ℝ := max 1 (B*(1+v⁻¹))
  let H : ℝ := max Q (2*Cf*Q^2)
  have hQ : 1≤Q := le_max_left _ _
  have hH : 1≤H := hQ.trans (le_max_left _ _)
  refine ⟨H,hH,?_⟩
  intro F N s P Bs h hτ z u hu X E
  have hn : 0<N := by have := h.two; omega
  have hr : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hsw : s∈paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hwin (σ : ℝ) (hσ : σ∈Icc (0:ℝ) 1) :
      s+v*σ∈Icc (-pad/2) (F.E.T+pad/2) := by
    have h₀ : 0≤v*σ := mul_nonneg hv.le hσ.1
    have h₁ : v*σ≤v := mul_le_of_le_one_right hv.le hσ.2
    exact ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hI : u-s∈Icc (0:ℝ) v := ⟨sub_nonneg.mpr hu.1,by
    linarith [hu.2,h.mem.1,h.ok.length]⟩
  obtain ⟨hc,hjet⟩ := hRjet h.env.data h.env.flow hv hv₁ hr.le hsw hwin z (u-s) hI
  rw [show s+(u-s)=u by ring] at hc hjet
  have hX : ContDiff ℝ 2 X := hc.of_le (by norm_num)
  have hXb (j : ℕ) (hj : 1≤j) (hj2 : j≤2) (x : Pos) :
      ‖iteratedFDeriv ℝ j X x‖≤Q*scRf N^j := by
    refine (hjet j hj (hj2.trans (by norm_num)) x).trans ?_
    interval_cases j
    · rw [pow_one,pow_one,show B*v*(scRf N/v)=B*scRf N by field_simp]
      apply mul_le_mul_of_nonneg_right _ hr.le
      exact (le_mul_of_one_le_right hB (le_add_of_nonneg_right (inv_nonneg.mpr hv.le) : 1≤1+v⁻¹)).trans (le_max_right _ _)
    · rw [show B*v*(scRf N/v)^2=B*v⁻¹*scRf N^2 by field_simp]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one : v⁻¹≤1+v⁻¹) hB).trans (le_max_right _ _))
  obtain ⟨hEc,_,hEb⟩ := clampedField_jets h.env.data
  have huW : u∈Icc (-pad/2) (F.E.T+pad/2) :=
    ⟨by linarith [h.ok.start,h.mem.1,hu.1],by linarith [h.ok.stop,hu.2]⟩
  have hEE : clampedField F.E.T pad F.E.f u = ChaosF.E F.E.f u := by
    unfold clampedField
    rw [fieldClamp_eq huW]
  have he' := frozen_field_along_path_jets (clampedField F.E.T pad F.E.f u) X Cf (scRf N) Q
    hCf hr.le hQ (hEc.contDiff u) hX (fun j hj x => hEb u j (hj.trans (by norm_num)) x) hXb
  rw [hEE] at he'
  refine ⟨hX,he'.1,fun x => (hXb 2 (by norm_num) le_rfl x).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),fun x => (he'.2 2 le_rfl x).trans ?_⟩
  norm_num
  rw [mul_pow]
  exact (le_of_eq (by ring : 2 * Cf * (Q ^ 2 * scRf N ^ 2) = (2*Cf*Q^2)*scRf N^2)).trans
    (mul_le_mul_of_nonneg_right (le_max_right Q (2*Cf*Q^2)) (sq_nonneg (scRf N)))

end ChaosF.S6
