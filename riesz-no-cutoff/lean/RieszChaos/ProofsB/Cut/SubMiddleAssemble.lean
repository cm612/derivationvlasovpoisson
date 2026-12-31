module

public import RieszChaos.ProofsB.Cut.SubStageSum
public import RieszChaos.ProofsB.Cut.SubMiddleGrid
public import RieszChaos.ProofsB.Cut.SubSmall

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Finset
open scoped Topology

noncomputable def cut_sub_midpoint_interval : Set ℝ := Icc ((17:ℝ)/100) (5612/10000)

noncomputable def cut_sub_midpoint_kernel (D : CutTrial) (z : ℝ) (N : ℕ) :=
  shellSymmetrisedKernel D.α D.χ ((expScalesSubcritical z).r N) (D.F N)

def cut_sub_midpoint_shells (D : CutTrial) : Prop :=
  ∃ P : ℝ → (N : ℕ) → ConfigObservable N, ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ cut_sub_midpoint_interval,
      SmoothSymmetricCorrection D.T (D.S N) (P z N) ∧ ∀ s ∈ Icc 0 D.T,
        MicroIntegrable D.T (D.F N) (D.S N) (P z N) (cut_sub_midpoint_kernel D z N) s ∧
        cut_sub_stage_error D N (P z N) (cut_sub_midpoint_kernel D z N) s ≤ C*(N:ℝ)^(-δ)

set_option maxHeartbeats 650000 in
theorem cut_sub_middle_of_shells (D : CutTrial)
    (hfree : ∀ N s, s ∈ Icc 0 D.T → ∀ᵐ Z ∂productLaw (D.F N) s N, IsCollisionFree Z)
    (hTel : ∀ N : ℕ, 2 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ z w : Phase,
      (∑ k ∈ range (cut_sub_middle_count N), shellSymmetrisedKernel D.α D.χ
        (cut_sub_middle_radius N / (2:ℝ)^k) (D.F N) s z w) = cut_sub_middle_kernel D N s z w)
    (h : cut_sub_midpoint_shells D) : cut_sub_decaying_stage D (cut_sub_middle_kernel D) := by
  obtain ⟨P,C,hC,δ,hδ,H⟩ := h
  let n := cut_sub_middle_count
  let Q (N k : ℕ) := cut_sub_midpoint_kernel D (cut_sub_middle_param N k) N
  let V : (N : ℕ) → ConfigObservable N := fun N s Z =>
    ∑ k ∈ range (n N), P (cut_sub_middle_param N k) N s Z
  have H' : ∀ᶠ N : ℕ in atTop, SmoothSymmetricCorrection D.T (D.S N) (V N) ∧
      ∀ s ∈ Icc 0 D.T, MicroIntegrable D.T (D.F N) (D.S N) (V N) (cut_sub_middle_kernel D N) s ∧
        cut_sub_stage_error D N (V N) (cut_sub_middle_kernel D N) s ≤
          (Real.log 2)⁻¹*C*(N:ℝ)^(-(δ/2)) := by
    filter_upwards [H,cut_sub_shell_count (show 0 < δ/2 by positivity),
      eventually_ge_atTop (2:ℕ)] with N H hcnt hN
    have hN0 : 0 < (N:ℝ) := Nat.cast_pos.mpr (show 0 < N by omega)
    have hK (k : ℕ) (hk : k < n N) :=
      cut_sub_middle_param_spec hN (show k ≤ cut_sub_middle_count N from hk.le)
    let Vk := fun k => P (cut_sub_middle_param N k) N
    have hReg (k : ℕ) (hk : k < n N) := (H _ (hK k hk).1).1
    refine ⟨indg_ssc_sum _ Vk hReg,fun s hs => ?_⟩
    have hMic (k : ℕ) (hk : k < n N) := ((H _ (hK k hk).1).2 s hs).1
    have hSum := cut_sub_stage_sum D N hs (hfree N s hs) (n N) Vk (Q N) hReg hMic
    have hEq (z w : Phase) : (∑ k ∈ range (n N), Q N k s z w) = cut_sub_middle_kernel D N s z w := by
      refine (Finset.sum_congr rfl (fun k hk => ?_)).trans (hTel N hN s hs z w)
      simp only [Q,cut_sub_midpoint_kernel,(hK k (mem_range.mp hk)).2]
    have hEq' : (fun z w => ∑ k ∈ range (n N), Q N k s z w) = cut_sub_middle_kernel D N s :=
      funext fun z => funext (hEq z)
    refine ⟨indg_microIntegrable_congr hEq hSum.2.1,?_⟩
    have he := hSum.2.2
    unfold cut_sub_stage_error at he
    dsimp only at he
    rw [hEq'] at he
    refine he.trans ?_
    have Hsum : (∑ k ∈ range (n N), cut_sub_stage_error D N (Vk k) (Q N k) s) ≤
        (n N:ℝ)*(C*(N:ℝ)^(-δ)) := by
      calc
        _ ≤ ∑ _ ∈ range (n N), C*(N:ℝ)^(-δ) :=
          sum_le_sum (fun k hk => ((H _ (hK k (mem_range.mp hk)).1).2 s hs).2)
        _ = _ := by simp [nsmul_eq_mul]
    change (∑ k ∈ range (n N), cut_sub_stage_error D N (Vk k) (Q N k) s) ≤ _
    refine Hsum.trans ((mul_le_mul_of_nonneg_right hcnt (by positivity)).trans_eq ?_)
    rw [show (Real.log 2)⁻¹ * (N:ℝ)^(δ/2) * (C*(N:ℝ)^(-δ)) =
        ((Real.log 2)⁻¹*C) * ((N:ℝ)^(δ/2)*(N:ℝ)^(-δ)) by ring,
      ← Real.rpow_add hN0,show δ/2 + -δ = -(δ/2) by ring]
  refine ⟨V,H'.mono (fun _ h => ⟨h.1,fun s hs => (h.2 s hs).1⟩),?_⟩
  intro ε hε
  have hlim := cut_sub_power_vanishes (by positivity : 0 < δ/2) ((Real.log 2)⁻¹*C)
  filter_upwards [H',hlim.eventually (Iic_mem_nhds hε)] with N h hεN
  exact fun s hs => (h.2 s hs).2.trans hεN

end RieszChaos.ProofsB
