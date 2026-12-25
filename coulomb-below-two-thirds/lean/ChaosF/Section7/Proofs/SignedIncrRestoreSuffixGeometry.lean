module

public import ChaosF.Section7.Proofs.SignedIncrRestoreSuffixLipschitz
public import ChaosF.Section7.Proofs.SignedIncrPincJets
public import ChaosF.Section7.Proofs.SignedIncrQBound
public import ChaosF.Section6.Proofs.ProbeStabilityBase

@[expose] public section
namespace ChaosF.S7
open Set Metric S6 ChaosF.Proofs

/-- Simultaneous variations of all offsets are paid by the coarse
receiver row. This is the extra input needed to retain the product
change of variables after translating the fine-force arguments. -/
theorem signed_restore_suffix_geometry (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (P : Prof) (Bs : ℕ → ℝ) (T pad cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (Zh : Config N) (ξ ξ' : Fin N → Pos)
      (hξ : ∀ k, ‖ξ k‖ ≤ 1) (hξ' : ∀ k, ‖ξ' k‖ ≤ 1)
      (d : ℝ) (hd : 0 ≤ d) (hξd : ∀ k, ‖ξ k-ξ' k‖ ≤ d)
      (i j : Fin N) (t : ℝ), t ∈ Icc L.I.b L.T' →
      ‖Qhat F L χ Zh (shift Zh ξ) i j t-Qhat F L χ Zh (shift Zh ξ') i j t‖ ≤
        (2160*max 0 (Bs 1))*scRf N*d*
        (∑ k ∈ (Finset.univ.erase i).erase j,
          (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) := by
  obtain ⟨K,hK,hpinc⟩ := signed_incr_pinc_jets Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N L χ P Bs T pad cf h Λ hL hOut hτ hτs hR hRτ hsmall hexp Zh ξ ξ' hξ hξ' d hd
    hξd i j t ht
  let s := L.I.a
  let R := scRf N
  let τ := scTau N
  let Z := shift Zh ξ
  let Z' := shift Zh ξ'
  let U₀ (η : Fin N → Pos) := Uhat F L χ Zh (shift Zh η)
  let S := Icc L.I.b t
  let J := Icc L.I.b L.T'
  have hRD : 0 ≤ R*d := mul_nonneg hR.le hd
  have hS : S ⊆ J := Icc_subset_Icc le_rfl ht.2
  have hSF := hS.trans (signed_suffix_subset hL)
  have ha : s ∈ Icc 0 F.E.T := ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
  have hb : L.I.b ∈ Icc 0 F.E.T := ⟨ha.1.trans hL.order,hL.suffix.trans (hL.stop.trans h.ok.stop)⟩
  have hcap : 0 ≤ T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hJ (k : Fin N) : ‖Jhat F L χ Zh k‖ ≤ T0 L :=
    (signed_rproj_norm _ hcap _).trans_le (min_le_left _ _)
  have hCoeff (k : Fin N) : K*τ*‖Jhat F L χ Zh k‖ ≤ R/2 := by
    have h₁ := mul_le_mul_of_nonneg_left (hJ k) (mul_nonneg hK.le hτ.le)
    change K*τ*‖Jhat F L χ Zh k‖ ≤ R/2
    linarith only [h₁,hsmall]
  have hjet (k : Fin N) (u : ℝ) (hu : u ∈ S) :=
    hpinc L P Bs T pad cf h hL hOut hτ hτs hR.le hRτ (Zh k) (Jhat F L χ Zh k) u (hS hu)
  have hV (η : Fin N → Pos) (k : Fin N) (u : ℝ) (hu : u ∈ S) :
      ‖U₀ η k u‖ ≤ R/2 := by
    have hh := (hjet k u hu).2 (η k) 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at hh
    exact hh.trans (hCoeff k)
  have hVd (k : Fin N) (u : ℝ) (hu : u ∈ S) : ‖U₀ ξ k u-U₀ ξ' k u‖ ≤ R*d/2 := by
    let g := fun y : Pos => pinc F L ((Zh k).1-R • y,(Zh k).2) u (Jhat F L χ Zh k)
    have hg : ContDiff ℝ 2 g := (hjet k u hu).1
    have hG (y : Pos) : ‖fderiv ℝ g y‖ ≤ R/2 := by
      have hh := (hjet k u hu).2 y 1 (by norm_num)
      rw [norm_iteratedFDeriv_one] at hh
      exact hh.trans (hCoeff k)
    change ‖g (ξ k)-g (ξ' k)‖ ≤ _
    exact ((Convex.norm_image_sub_le_of_norm_fderiv_le
      (s:=univ) (fun z _ => hg.differentiable (by norm_num) z)
      (fun z _ => hG z) convex_univ (mem_univ _) (mem_univ _)).trans
      (mul_le_mul_of_nonneg_left (hξd k) (by positivity))).trans_eq (by ring)
  have hcont (η : Fin N → Pos) (k : Fin N) : ContinuousOn (U₀ η k) S := by
    let Y := shift Zh η
    have hex : Continuous (fun u => signedUext F L Y (Jhat F L χ Zh) k u) :=
      (signedUext_continuous F L h.env k).comp ((continuous_const (y := (Y,Jhat F L χ Zh))).prodMk continuous_id)
    apply hex.continuousOn.congr
    intro u hu
    have htime : u∈Icc 0 F.E.T := ⟨hb.1.trans hu.1,hu.2.trans (ht.2.trans (hL.stop.trans h.ok.stop))⟩
    simp [U₀,signedUext,Uhat,pinc,Y,predFlowExt_eq F htime hb]
    rw [predFlowExt_eq F hb ha]
  have hZ k : ‖Z k-Z' k‖ ≤ R*d := by
    change ‖(((Zh k).1-R • ξ k)-((Zh k).1-R • ξ' k),(Zh k).2-(Zh k).2)‖ ≤ _
    rw [sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),
      show (Zh k).1-R • ξ k-((Zh k).1-R • ξ' k)=R • (ξ' k-ξ k) by rw [smul_sub]; abel,
      norm_smul,Real.norm_of_nonneg hR.le,norm_sub_rev (ξ' k) (ξ k)]
    exact mul_le_mul_of_nonneg_left (hξd k) hR.le
  have hclose (η : Fin N → Pos) (hη : ∀ k, ‖η k‖ ≤ 1) (a k : Fin N) (u : ℝ) (hu : u ∈ S) :
      let x := (F.rel s (shift Zh η) a k u).1
      let X := (F.rel s Zh a k u).1
      ‖x-X‖ ≤ 5*R ∧ ‖x+U₀ η a u-U₀ η k u-X‖ ≤ 5*R := by
    let x := (F.rel s (shift Zh η) a k u).1
    let X := (F.rel s Zh a k u).1
    have hn : ‖x-X‖ ≤ 4*R :=
      (norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh η hη a k u (hSF hu))
    have hU₁ : ‖U₀ η a u-U₀ η k u‖ ≤ R :=
      ((norm_sub_le _ _).trans (add_le_add (hV η a u hu) (hV η k u hu))).trans_eq (by ring)
    refine ⟨hn.trans (by linarith only [hR]),?_⟩
    change ‖x+U₀ η a u-U₀ η k u-X‖ ≤ _
    rw [show x+U₀ η a u-U₀ η k u-X=(x-X)+(U₀ η a u-U₀ η k u) by abel]
    exact ((norm_add_le _ _).trans (add_le_add hn hU₁)).trans_eq (by ring)
  have hrow (a b : Fin N) :=
    signed_restore_suffix_lipschitz_row L χ P Bs T pad Cf cf h hL hOut Zh Z Z' a b t 5 (10*R*d)
      ht hR (by norm_num) (by positivity) (hcont ξ) (hcont ξ') (fun k _ u hu => by
        have h₁ := hclose ξ hξ a k u hu
        have h₂ := hclose ξ' hξ' a k u hu
        refine ⟨h₁.1,h₂.1,h₁.2,h₂.2,?_⟩
        let x := (F.rel s Z a k u).1
        let y := (F.rel s Z' a k u).1
        have hrel : ‖x-y‖ ≤ 4*(R*d) :=
          probe_rel_diff s Z Z' P Bs T pad Cf cf (R*d) h hexp hRD hZ a k u (hSF hu)
        change ‖x-y‖+‖(x+U₀ ξ a u-U₀ ξ k u)-(y+U₀ ξ' a u-U₀ ξ' k u)‖ ≤ _
        rw [show (x+U₀ ξ a u-U₀ ξ k u)-(y+U₀ ξ' a u-U₀ ξ' k u) =
          ((x-y)+(U₀ ξ a u-U₀ ξ' a u))-(U₀ ξ k u-U₀ ξ' k u) by abel]
        exact (add_le_add hrel ((norm_sub_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add hrel (hVd a u hu))) (hVd k u hu)))).trans
          (by nlinarith only [hRD]))
  unfold Qhat dzQ
  rw [sub_sub_sub_comm]
  refine ((norm_sub_le _ _).trans (add_le_add (hrow i j) (hrow j i))).trans_eq ?_
  have hswap : (Finset.univ.erase j).erase i=(Finset.univ.erase i).erase j := by
    ext k
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    exact and_comm
  rw [hswap,Finset.sum_add_distrib]
  change (1+5)^3*max 0 (Bs 1)*(10*R*d)*_+(1+5)^3*max 0 (Bs 1)*(10*R*d)*_ = _
  ring

end ChaosF.S7
