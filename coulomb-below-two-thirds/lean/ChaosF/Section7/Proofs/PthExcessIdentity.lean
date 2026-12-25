module

public import ChaosF.Section7.Proofs.PthPathDiff

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory

set_option backward.isDefEq.respectTransparency false in
/-- The reference difference is the transported step impulse plus the field difference after relaunch. -/
theorem pth_excess_identity {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N)
    (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : L.Ok F Λ)
    (hz : F.E.Solution Z) (b : Bool) (i : Fin N) (t : ℝ) (ht : t ∈ Icc F.α F.θ) :
    let s := L.I.from' b
    let s' := L.I.from' (!b)
    let X (w u : ℝ) := (F.path w (Z w) i u).1
    let H (w u : ℝ) := ChaosF.E F.E.f u (X w u)
    let A u := charge N • ∑ k ∈ Finset.univ.erase i, F.E.K N ((Z u i).1 - (Z u k).1)
    ‖X s' t - X s t‖ ≤ ‖∫ u in L.I.a..L.I.b, (t - u) • (A u - H s u)‖ +
      ‖∫ u in s'..t, (t - u) • (H s' u - H s u)‖ := by
  intro s s' X H A
  let J := Icc F.α F.θ
  let V := fun w u => (F.path w (Z w) i u).2
  let R := fun w u => X w u + (t - u) • V w u
  let Ph := fun u => (Z u i).1 + (t - u) • (Z u i).2
  let JA := fun a d => ∫ u in a..d, (t - u) • A u
  let JH := fun w a d => ∫ u in a..d, (t - u) • H w u
  have hbase := hF b
  have ha : L.I.a ∈ J := ⟨ho.start, ho.order.trans (ho.suffix.trans ho.stop)⟩
  have hb : L.I.b ∈ J := ⟨ho.start.trans ho.order, ho.suffix.trans ho.stop⟩
  have hwin (u : ℝ) (hu : u ∈ J) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [hbase.ok.start, hu.1, hbase.env.data.pad_pos],
      by linarith [hbase.ok.stop, hu.2, hbase.env.data.pad_pos]⟩
  have hwin' : J ⊆ Ioo (-pad / 2) (F.E.T + pad / 2) := by
    intro u hu
    exact ⟨by linarith [hbase.ok.start, hu.1, hbase.env.data.pad_pos],
      by linarith [hbase.ok.stop, hu.2, hbase.env.data.pad_pos]⟩
  have hHc (r : Bool) : ContinuousOn (H (L.I.from' r)) J := by
    let w := L.I.from' r
    let G := fun u => charge N • ∑ k ∈ (Finset.univ.erase i).erase i,
      F.KR (F.rel w (Z w) i k u).1
    have hGc : ContinuousOn G J :=
      (show ContinuousOn (fun _ : ℝ => charge N) J from continuousOn_const).smul
        (continuousOn_finsetSum _ fun k _ => (hF r).ok.trunc.smooth.continuous.comp_continuousOn
          (guard_rel_cont w (Z w) P Bs T pad Cf cf (hF r) i k).fst)
    have hAc : ContinuousOn (F.acc w (Z w) i i) J :=
      (cap_acc_cont w (Z w) P Bs T pad Cf cf (hF r) i i).mono hwin'
    have he (u : ℝ) : G u - F.acc w (Z w) i i u = H w u := by
      change G u - (G u - H w u) = H w u
      abel
    exact (hGc.sub hAc).congr (fun u _ => (he u).symm)
  have hRef (r : Bool) (a d : ℝ) (ha : a ∈ J) (hd : d ∈ J) :
      R (L.I.from' r) d = R (L.I.from' r) a + JH (L.I.from' r) a d := by
    let w := L.I.from' r
    have hsub : uIcc a d ⊆ J := uIcc_subset_Icc ha hd
    have hder (u : ℝ) (hu : u ∈ uIcc a d) :=
      (hF r).env.flow.deriv w (hwin w (hF r).mem) u (hwin u (hsub hu)) (Z w i)
    exact pth_affine_duhamel a d t (X w) (V w) (H w)
      (fun u hu => (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hder u hu))
      (fun u hu => (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hder u hu))
      ((hHc r).mono hsub)
  have hself (r : Bool) : R (L.I.from' r) (L.I.from' r) = Ph (L.I.from' r) := by
    have he := (hF r).env.flow.self (L.I.from' r) (hwin _ (hF r).mem) (Z (L.I.from' r) i)
    change (F.path (L.I.from' r) (Z (L.I.from' r)) i (L.I.from' r)) = _ at he
    simp only [R, Ph, X, V, he]
  have hend (w : ℝ) : R w t = X w t := by simp [R]
  have hε : 0 < F.E.ε N :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hPhys : Ph L.I.b = Ph L.I.a + JA L.I.a L.I.b :=
    pth_physical_affine L F.E Z hz hbase.env.cut hε t i
  have hPhys' : Ph s' = Ph s + JA s s' := by
    cases b
    · exact hPhys
    · change Ph L.I.a = Ph L.I.b + JA L.I.b L.I.a
      have hsymm : JA L.I.b L.I.a = -JA L.I.a L.I.b := intervalIntegral.integral_symm _ _
      rw [hsymm, hPhys]
      abel
  have h₁ := hRef (!b) s' t (hF (!b)).mem ht
  have h₂ := hRef b s' t (hF (!b)).mem ht
  have h₃ := hRef b s s' hbase.mem (hF (!b)).mem
  change R s' t = R s' s' + JH s' s' t at h₁
  change R s t = R s s' + JH s s' t at h₂
  change R s s' = R s s + JH s s s' at h₃
  have hident : X s' t - X s t =
      (JA s s' - JH s s s') + (JH s' s' t - JH s s' t) := by
    rw [hend] at h₁ h₂
    rw [h₃, hself b] at h₂
    rw [hself (!b)] at h₁
    rw [h₁, h₂, hPhys']
    abel
  have hA : Continuous A :=
    (continuous_finsetSum _ fun k hk => pth_physical_force_cont F.E Z hz hbase.env.cut hε i k
      (Finset.ne_of_mem_erase hk).symm).const_smul (charge N)
  have hdifference (G G' : ℝ → Pos) (hG : ContinuousOn G J) (hG' : ContinuousOn G' J)
      (a d : ℝ) (ha : a ∈ J) (hd : d ∈ J) :
      (∫ u in a..d, (t - u) • (G u - G' u)) =
        (∫ u in a..d, (t - u) • G u) - ∫ u in a..d, (t - u) • G' u := by
    have hsub : uIcc a d ⊆ J := uIcc_subset_Icc ha hd
    have hweight : ContinuousOn (fun u : ℝ => t - u) (uIcc a d) :=
      continuousOn_const.sub continuousOn_id
    simp_rw [smul_sub]
    exact intervalIntegral.integral_sub (hweight.smul (hG.mono hsub)).intervalIntegrable
      (hweight.smul (hG'.mono hsub)).intervalIntegrable
  have hstepnorm : ‖JA s s' - JH s s s'‖ = ‖∫ u in L.I.a..L.I.b, (t - u) • (A u - H s u)‖ := by
    have he := hdifference A (H s) hA.continuousOn (hHc b) s s' hbase.mem (hF (!b)).mem
    change (∫ u in s..s', (t - u) • (A u - H s u)) = JA s s' - JH s s s' at he
    rw [← he]
    cases b
    · rfl
    · change ‖∫ u in L.I.b..L.I.a, (t - u) • (A u - H s u)‖ = _
      rw [intervalIntegral.integral_symm, norm_neg]
  have htail := hdifference (H s') (H s) (hHc (!b)) (hHc b) s' t (hF (!b)).mem ht
  change (∫ u in s'..t, (t - u) • (H s' u - H s u)) = JH s' s' t - JH s s' t at htail
  rw [hident, ← htail, ← hstepnorm]
  exact norm_add_le _ _

end ChaosF.Proofs
