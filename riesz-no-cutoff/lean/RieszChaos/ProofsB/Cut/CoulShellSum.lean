module

public import RieszChaos.ProofsB.Cut.CoulShellRates
public import RieszChaos.ProofsB.IndGClos
public import RieszChaos.ProofsB.M3.ExplicitRaw

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set Finset
open scoped ENNReal

noncomputable def cut_coul_shell_count_at (N : ℕ) : ℕ :=
  cut_shell_count (signRstar scalesRowCoulomb N) (signH scalesRowCoulomb N)

noncomputable def cut_coul_shell_top_at (N : ℕ) : ℝ :=
  cut_shell_top (signRstar scalesRowCoulomb N) (signH scalesRowCoulomb N)

noncomputable def cut_coul_shell_param (N k : ℕ) : ℝ :=
  if h : 2 ≤ N ∧ k ≤ cut_coul_shell_count_at N then
    Classical.choose (cut_coul_shell_window h.1 h.2)
  else 0

theorem cut_coul_shell_param_spec {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ cut_coul_shell_count_at N) :
    cut_coul_shell_param N k ∈ Icc ((95:ℝ)/1000) (5457/10000) ∧
      (expScalesCoulomb (cut_coul_shell_param N k)).r N =
        cut_coul_shell_top_at N / (2:ℝ)^k := by
  have hh : 2 ≤ N ∧ k ≤ cut_coul_shell_count_at N := ⟨hN,hk⟩
  rw [cut_coul_shell_param, dite_eq_left hh]
  obtain ⟨hK,hr⟩ := Classical.choose_spec (cut_coul_shell_window hh.1 hh.2)
  exact ⟨hK,hr.symm⟩

noncomputable def cut_coul_shell_correction
    (P : ℝ → (N : ℕ) → ConfigObservable N) (N : ℕ) : ConfigObservable N :=
  fun s Z => ∑ k ∈ Finset.range (cut_coul_shell_count_at N), P (cut_coul_shell_param N k) N s Z

noncomputable def cut_coul_shell_kernel
    (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (N : ℕ) : ℝ → Phase → Phase → ℝ :=
  fun s z w => ∑ k ∈ Finset.range (cut_coul_shell_count_at N),
    shellSymmetrisedKernel 2 χ (cut_coul_shell_top_at N / (2:ℝ)^k) f s z w

theorem cut_coul_shell_transport {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile 2 T f) {χ : ℝ → ℝ} {S : (N : ℕ) → ℝ → Config N → Config N}
    {P : ℝ → (N : ℕ) → ConfigObservable N}
    (hP : mthree_result 2 T f (Icc ((95:ℝ)/1000) (5457/10000)) expScalesCoulomb χ S P)
    (hReg : ∀ z ∈ Icc ((95:ℝ)/1000) (5457/10000), ∀ N,
      ContDiffOn ℝ 1 (Function.uncurry (P z N)) (profileTimeInterval T ×ˢ (univ : Set (Config N))))
    {N : ℕ} (hN : 2 ≤ N) :
    Measurable (Function.uncurry (cut_coul_shell_correction P N)) ∧
    TransportDifferentiable T (S N) (cut_coul_shell_correction P N) ∧
    ContDiffOn ℝ 1 (Function.uncurry (cut_coul_shell_correction P N))
      (profileTimeInterval T ×ˢ (univ : Set (Config N))) ∧
    (∀ s (τ : Equiv.Perm (Fin N)) Z, cut_coul_shell_correction P N s (Z ∘ τ) =
      cut_coul_shell_correction P N s Z) ∧
    ∀ s ∈ Icc 0 T, MicroIntegrable T f (S N) (cut_coul_shell_correction P N)
      (cut_coul_shell_kernel f χ N) s := by
  obtain ⟨hSym,hMeas,hTrans,hMic,_,_,_⟩ := hP
  let n := cut_coul_shell_count_at N
  let R := cut_coul_shell_top_at N
  let Pk := fun k => P (cut_coul_shell_param N k) N
  let β := fun k => shellSymmetrisedKernel 2 χ (R/(2:ℝ)^k) f
  have hK (k : ℕ) (hk : k < n) :=
    cut_coul_shell_param_spec hN (show k ≤ cut_coul_shell_count_at N from hk.le)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.measurable_fun_sum _ fun k hk => hMeas _ (hK k (Finset.mem_range.mp hk)).1 N
  · intro s hs Z hZ
    apply DifferentiableWithinAt.fun_sum
    intro k hk
    exact hTrans _ (hK k (Finset.mem_range.mp hk)).1 N s hs Z hZ
  · exact ContDiffOn.sum fun k hk => hReg _ (hK k (Finset.mem_range.mp hk)).1 N
  · intro s τ Z
    exact Finset.sum_congr rfl fun k hk => hSym _ (hK k (Finset.mem_range.mp hk)).1 N s τ Z
  · intro s hs
    have hT (k : ℕ) (hk : k < n) : TransportDifferentiable T (S N) (Pk k) :=
      hTrans _ (hK k hk).1 N
    have hI (k : ℕ) (hk : k < n) : MicroIntegrable T f (S N) (Pk k) (β k) s := by
      unfold β
      rw [← (hK k hk).2]
      exact hMic _ (hK k hk).1 N s hs
    have hzero : Integrable (fun Z : Config N => pairKernelAverage (fun _ _ => 0) Z)
        (productLaw f s N) := by
      simp only [indg_pairAvg_zero]
      exact integrable_zero _ _ _
    change MicroIntegrable T f (S N) (fun r Z => ∑ k ∈ Finset.range n, Pk k r Z)
      (fun r z w => ∑ k ∈ Finset.range n, β k r z w) s
    simpa only [add_zero] using
      (indg_micro_sum n Pk β (fun _ _ _ => 0) (profileTimeInterval_subset hs)
        (indg_ae_collisionFree hf (profileTimeInterval_subset hs) N) hT hI hzero)

theorem cut_coul_shell_first_sum {N n : ℕ} {f : ℝ → Phase → ℝ} {s : ℝ}
    (P : ℕ → Config N → ℝ) (hP : ∀ k < n, Integrable (P k) (productLaw f s N)) :
    configL1Norm f s (fun Z => ∑ k ∈ Finset.range n, P k Z) ≤
      ∑ k ∈ Finset.range n, configL1Norm f s (P k) := by
  unfold configL1Norm
  have hi : Integrable (fun Z => ∑ k ∈ Finset.range n, P k Z) (productLaw f s N) :=
    integrable_finsetSum _ fun k hk => hP k (Finset.mem_range.mp hk)
  have ha : Integrable (fun Z => ∑ k ∈ Finset.range n, |P k Z|) (productLaw f s N) :=
    integrable_finsetSum _ fun k hk => (hP k (Finset.mem_range.mp hk)).abs
  calc
    _ ≤ ∫ Z, (∑ k ∈ Finset.range n, |P k Z|) ∂productLaw f s N :=
      integral_mono hi.abs ha fun Z => abs_sum_le_sum_abs _ _
    _ = _ := integral_finsetSum _ fun k hk => (hP k (Finset.mem_range.mp hk)).abs

end RieszChaos.ProofsB
