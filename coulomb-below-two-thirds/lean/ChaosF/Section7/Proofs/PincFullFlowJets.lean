module
public import ChaosF.Section5.Proofs.LagReferenceBounds
public import ChaosF.Section7.Proofs.SignedIncrFixedShiftJets

@[expose] public section
namespace ChaosF.S7
open Set CoulombCutoff RepulsiveChaos ChaosF.Proofs
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

/-- Unscaled full-phase jets over a fixed positive lag v. The
constant may depend on v, but not the actual travel time a≤v. -/
theorem pinc_full_flow_jets (C v : ℝ) (hC : 0≤C) (hv : 0<v) (hv1 : v≤1) :
    ∃ K : ℝ, 0<K ∧ ∀ {T pad c : ℝ} {f : ℝ→Phase→ℝ} {φ : ℝ→ℝ→Phase→Phase},
      ChaosData T pad C c f→ReferenceFlow T pad f φ→∀ s,
      s∈paddedWindow T pad→(∀ σ∈Icc (0:ℝ) 1,s+v*σ∈Icc (-pad/2) (T+pad/2))→
      ∀ a∈Icc (0:ℝ) v,
        ContDiff ℝ 3 (φ (s+a) s) ∧
        ∀ n,1≤n→n≤3→∀ z,‖iteratedFDeriv ℝ n (φ (s+a) s) z‖≤K := by
  obtain ⟨B,hB,hFlow⟩ := lagReference_bounds C hC
  let K := (B+1)*(v⁻¹)^3
  have hK : 0<K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro T pad c f φ hf hφ s hs hw a ha
  let G := fun e : Phase=>φ (s+a) s ((v • e.1,e.2))
  let L : Phase→L[ℝ] Phase := (v⁻¹ • ContinuousLinearMap.fst ℝ Pos Pos).prod (ContinuousLinearMap.snd ℝ Pos Pos)
  obtain ⟨hG,hGb⟩ := hFlow hf hφ hv hv1 hv.le le_rfl hs hw (0:Phase) a ha
  simp only [zero_add] at hG hGb
  have hG' : ContDiff ℝ 3 G := hG
  have hL : ‖L‖≤v⁻¹ := by
    apply L.opNorm_le_bound (inv_nonneg.mpr hv.le)
    intro x
    change ‖(v⁻¹ • x.1,x.2)‖≤v⁻¹*‖x‖
    rw [Prod.norm_def,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hv.le)]
    exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr hv.le))
      ((le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) (one_le_inv₀ hv |>.mpr hv1)))
  have he : φ (s+a) s= G ∘ L := by
    funext z
    change φ (s+a) s z=φ (s+a) s (v • (v⁻¹ • z.1),z.2)
    rw [smul_smul,mul_inv_cancel₀ hv.ne',one_smul]
  rw [he]
  have hGc : ContDiff ℝ 3 (G ∘ L) := hG'.comp L.contDiff
  refine ⟨hGc,?_⟩
  intro n hn hn3 z
  have hGb' (x : Phase) : ‖iteratedFDeriv ℝ n G x‖≤B := by
    have hnc : (n:ℕ∞ω)≤3 := by exact_mod_cast hn3
    have hE := hGb n hn hn3 x
    have hp : ‖iteratedFDeriv ℝ n (fun e=>(G e).1) x‖≤B*v := hE.1
    have hv' : ‖iteratedFDeriv ℝ n (fun e=>(G e).2) x‖≤B := hE.2
    change ‖iteratedFDeriv ℝ n (fun e=>((G e).1,(G e).2)) x‖≤_
    rw [iteratedFDeriv_prodMk hG'.fst.contDiffAt hG'.snd.contDiffAt hnc,ContinuousMultilinearMap.opNorm_prod]
    exact max_le (hp.trans (mul_le_of_le_one_right hB hv1)) hv'
  have hnC : (n:ℕ∞ω)≤3 := by exact_mod_cast hn3
  have H := norm_iteratedFDeriv_affine_le G L 0 n (hG'.of_le hnC) z
  simp only [add_zero] at H
  refine H.trans ?_
  have hL' : ‖L‖^n≤(v⁻¹)^3 := (pow_le_pow_left₀ (norm_nonneg _) hL _).trans
    (pow_le_pow_right₀ (one_le_inv₀ hv |>.mpr hv1) hn3)
  exact mul_le_mul (hGb' (L z) |>.trans (by linarith)) hL' (pow_nonneg (norm_nonneg _) _) (by linarith)

end ChaosF.S7
