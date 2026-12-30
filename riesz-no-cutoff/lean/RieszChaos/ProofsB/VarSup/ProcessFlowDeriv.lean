module

public import RieszChaos.Main.ProcessData

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter
open scoped Topology

/-- Differentiating an arbitrary forced trajectory in the backward Vlasov
frame leaves only the difference between its force and the Vlasov force. -/
theorem varSup_flow_deriv {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (D : LinearisedData α T f) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) T)
    (x : ℝ → Phase) (b : Pos) (hx : HasDerivAt x (velocity (x s), b) s) :
    HasDerivAt (fun r => D.Φ 0 r (x r))
      (fderiv ℝ (D.Φ 0 s) (x s) (0,b - rieszField α f s (position (x s)))) s := by
  let Φ := D.Φ
  let F (p : ℝ × Phase) := Φ 0 p.1 p.2
  let L := fderiv ℝ F (s,x s)
  let V := vlasovField α f s (x s)
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hT : s < T+1 := by linarith [hs.2]
  have hsn : profileTimeInterval T ∈ 𝓝 s := Icc_mem_nhds hs.1 hT
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1.le, hT.le⟩
  have hF : HasFDerivAt F L (s,x s) :=
    ((D.frame.characteristics.contDiffOn_backward.contDiffAt
      (prod_mem_nhds hsn univ_mem)).differentiableAt (by norm_num)).hasFDerivAt
  have hid : Φ s s (x s) = x s := D.frame.characteristics.identity s hs' (x s)
  have hΦ : HasDerivAt (fun r => Φ r s (x s)) V s := by
    have hd := (D.frame.characteristics.deriv s hs' s hs' (x s)).hasDerivAt hsn
    change HasDerivAt (fun r => Φ r s (x s)) (vlasovField α f s (Φ s s (x s))) s at hd
    rwa [hid] at hd
  have htraj : HasDerivAt (fun r => F (r, Φ r s (x s))) (L (1,V)) s :=
    hF.comp_hasDerivAt_of_eq s ((hasDerivAt_id s).prodMk hΦ)
      (show (s,x s) = (s,Φ s s (x s)) by rw [hid])
  have hconst : HasDerivAt (fun r => F (r, Φ r s (x s))) 0 s := by
    refine (hasDerivAt_const s (Φ 0 s (x s))).congr_of_eventuallyEq ?_
    filter_upwards [hsn] with r hr
    exact D.frame.characteristics.composition 0 h0 r hr s hs' (x s)
  have hzero : L (1,V) = 0 := htraj.unique hconst
  let w : Phase := (0,b - rieszField α f s (position (x s)))
  have hsplit : ((1 : ℝ), (velocity (x s), b)) = ((0 : ℝ), w) + (1,V) := by
    ext <;> simp [w, V, vlasovField]
  have hslice : fderiv ℝ (Φ 0 s) (x s) = L.comp (ContinuousLinearMap.inr ℝ ℝ Phase) :=
    (hF.comp (x s) (hasFDerivAt_prodMk_right s (x s))).fderiv
  have key : L (1,(velocity (x s), b)) = fderiv ℝ (Φ 0 s) (x s) w := by
    rw [hsplit, map_add, hzero, add_zero, hslice]
    rfl
  have hpair : HasDerivAt (fun r => (r,x r)) (1,(velocity (x s), b)) s :=
    (hasDerivAt_id s).prodMk hx
  have hcurve : HasDerivAt (fun r => Φ 0 r (x r)) (L (1,(velocity (x s), b))) s :=
    hF.comp_hasDerivAt_of_eq s hpair rfl
  rw [key] at hcurve
  exact hcurve

end RieszChaos.ProofsB
