module
public import ChaosF.Section7.Proofs.SignedIncrFixedShiftJets
public import ChaosF.Section7.Proofs.SignedIncrUhat
public import ChaosF.Section5.Proofs.LagReferenceBounds

@[expose] public section
namespace ChaosF.S7
open Set ChaosF.Proofs
open scoped ContDiff

/-- The one-particle suffix impulse varies smoothly with the launching
offset. Scaling phase positions by the lag preserves the factor tau
in all three displacement jets. -/
theorem signed_incr_pinc_jets (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0<K ∧ ∀ {F : S6.Pred} {N : ℕ} (L : Restart N)
    (P : S6.Prof) (Bs : ℕ → ℝ) (T pad cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ) (ho : L.Outer)
    (hτ : 0<scTau N) (hτs : scTau N ≤ min 1 (pad/2))
    (hR : 0 ≤ scRf N) (hRτ : scRf N ≤ scTau N)
    (z w : Phase) (u : ℝ) (hu : u ∈ Icc L.I.b L.T'),
    let U := fun x : Pos => pinc F L (z.1-scRf N • x,z.2) u w
    ContDiff ℝ 2 U ∧ ∀ x, ∀ j  ≤  (2:ℕ), ‖iteratedFDeriv ℝ j U x‖ ≤ K*scTau N*‖w‖ := by
  obtain ⟨C,hC,hFlow⟩ := lagReference_bounds Cf hCf
  let B := max 1 C
  let K := 2*(B+1)^3
  refine ⟨K,by unfold K B; positivity,?_⟩
  intro F N L P Bs T pad cf h Λ hL ho hτ hτs hR hRτ z w u hu
  let a := L.I.a
  let b := L.I.b
  let τ := scTau N
  let R := scRf N
  let S (x : Pos) : Phase := (z.1-R • x,z.2)
  let D (t : ℝ) := F.E.φ t a
  let E := F.E.φ u b
  have hτ1 : τ ≤ 1 := hτs.trans (min_le_left _ _)
  have haI : a ∈ Icc 0 F.E.T := ⟨h.ok.start.trans hL.start,hL.order.trans (hL.suffix.trans (hL.stop.trans h.ok.stop))⟩
  have hbI : b ∈ Icc 0 F.E.T := ⟨haI.1.trans hL.order,hL.suffix.trans (hL.stop.trans h.ok.stop)⟩
  have hwin (s : ℝ) (hs : s ∈ Icc 0 F.E.T) :
      s ∈ RepulsiveChaos.paddedWindow F.E.T pad ∧
      ∀ σ ∈ Icc (0:ℝ) 1,s+τ*σ ∈ Icc (-pad/2) (F.E.T+pad/2) := by
    have hp := h.env.data.pad_pos
    refine ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,?_⟩
    intro σ hσ
    have h₁ : 0 ≤ τ*σ := mul_nonneg hτ.le hσ.1
    have h₂ : τ*σ  ≤  pad/2 := (mul_le_of_le_one_right hτ.le hσ.2).trans (hτs.trans (min_le_right _ _))
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hlen := hL.suffix_len
  rw [ho.2.2.1] at hlen
  have hab : b-a ∈ Icc (0:ℝ) τ := ⟨sub_nonneg.mpr hL.order,by dsimp [a,b,τ]; linarith [hL.suffix]⟩
  have hbu : u-b ∈ Icc (0:ℝ) τ := ⟨sub_nonneg.mpr hu.1,by dsimp [a,b,τ]; linarith [hL.order,hu.2]⟩
  let z₀ := D b z
  let G := fun y : Phase => (E (z₀+(τ • y.1,y.2))).1
  obtain ⟨hEc,hEb⟩ := hFlow h.env.data h.env.flow hτ hτ1 hτ.le le_rfl
    (hwin b hbI).1 (hwin b hbI).2 z₀ (u-b) hbu
  rw [show b+(u-b)=u by ring] at hEc hEb
  have hG : ContDiff ℝ 3 G := hEc.fst
  let d : Phase := ((L.I.h/τ) • w.1,w.2)
  have hh : 0 ≤ L.I.h ∧ L.I.h ≤ τ := by
    rw [ho.1]
    have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := h.two; omega)
    refine ⟨by unfold sch1 powScale; positivity,?_⟩
    unfold τ sch1 scTau powScale
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := h.two; omega))
      (by norm_num [eta])
  have hd : ‖d‖ ≤ ‖w‖ := by
    unfold d
    rw [Prod.norm_def,norm_smul,Real.norm_of_nonneg (div_nonneg hh.1 hτ.le)]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hτ).2 hh.2)).trans (norm_fst_le _)) (norm_snd_le w)
  let H := fun y : Phase => G (y+d)-G y
  have hHs := signed_incr_fixed_shift_jets G d hG (C*τ) (fun x j hj hj₃ => (hEb j hj hj₃ x).1)
  let J : Pos →L[ℝ] Phase := (-R/τ) • ContinuousLinearMap.inl ℝ Pos Pos
  have hJ : ‖J‖ ≤ 1 := by
    unfold J
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg hR,abs_of_pos hτ]
    have hi : ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ 1 := by
      apply (ContinuousLinearMap.inl ℝ Pos Pos).opNorm_le_bound zero_le_one
      intro x
      simp [Prod.norm_def]
    exact (mul_le_of_le_one_right (div_nonneg hR hτ.le) hi).trans ((div_le_one hτ).2 hRτ)
  let F₀ := fun e : Phase => D b (z+(τ • e.1,e.2))
  obtain ⟨hFc,hFb⟩ := hFlow h.env.data h.env.flow hτ hτ1 hτ.le le_rfl
    (hwin a haI).1 (hwin a haI).2 z (b-a) hab
  rw [show a+(b-a)=b by ring] at hFc hFb
  let A := fun e : Phase => (τ⁻¹ • ((F₀ e).1-z₀.1),(F₀ e).2-z₀.2)
  have hAc : ContDiff ℝ 3 A := ((hFc.fst.sub contDiff_const).const_smul _).prodMk (hFc.snd.sub contDiff_const)
  have hAb (e : Phase) (j : ℕ) (hj : 1 ≤ j) (hj₃ : j ≤ 3) : ‖iteratedFDeriv ℝ j A e‖ ≤ C := by
    have hjc : (j : ℕ∞ω) ≤ 3 := by exact_mod_cast hj₃
    let f := fun e : Phase => (F₀ e).1-z₀.1
    let g := fun e : Phase => (F₀ e).2-z₀.2
    have hf : ContDiff ℝ 3 f := hFc.fst.sub contDiff_const
    have hg : ContDiff ℝ 3 g := hFc.snd.sub contDiff_const
    change ‖iteratedFDeriv ℝ j (fun e => (τ⁻¹ • f e,g e)) e‖ ≤ C
    rw [iteratedFDeriv_prodMk (hf.const_smul τ⁻¹).contDiffAt hg.contDiffAt hjc,
      ContinuousMultilinearMap.opNorm_prod]
    rw [iteratedFDeriv_const_smul_apply' (hf.of_le hjc).contDiffAt, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
    unfold f g
    rw [iteratedFDeriv_sub_const_apply hj,iteratedFDeriv_sub_const_apply hj]
    refine max_le ?_ (hFb j hj hj₃ e).2
    exact (mul_le_mul_of_nonneg_left (hFb j hj hj₃ e).1 (inv_nonneg.mpr hτ.le)).trans_eq
      (by rw [mul_comm C τ,←mul_assoc,inv_mul_cancel₀ hτ.ne',one_mul])
  have hSx (x : Pos) : F₀ (J x)=D b (S x) := by
    unfold F₀ S
    congr 1
    change (z.1+τ • ((-R/τ) • x),z.2+(-R/τ) • 0) = _
    rw [smul_zero,add_zero,smul_smul,show τ*(-R/τ) = -R from (mul_comm _ _).trans (div_mul_cancel₀ _ hτ.ne'),neg_smul,sub_eq_add_neg]
  have hshift (x : Pos) : pinc F L (S x) u w = H (A (J x)) := by
    unfold H G pinc
    have hs₁ : z₀+(τ • (A (J x)).1,(A (J x)).2)=D b (S x) := by
      change z₀+(τ • (τ⁻¹ • ((F₀ (J x)).1-z₀.1)),(F₀ (J x)).2-z₀.2) = _
      rw [smul_smul,mul_inv_cancel₀ hτ.ne',one_smul]
      exact (by
        rw [←hSx]; ext <;> simp <;> abel)
    have hs₂ : z₀+(τ • (A (J x)+d).1,(A (J x)+d).2) =
        D b (S x)+(L.I.h • w.1,w.2) := by
      rw [←hs₁]
      unfold d
      ext <;> simp only [Prod.fst_add,Prod.snd_add,smul_add,smul_smul,
        show τ*(L.I.h/τ)=L.I.h from (mul_comm _ _).trans (div_mul_cancel₀ _ hτ.ne')] <;> abel
    exact congrArg₂ (·-·) (congrArg (fun z => (E z).1) hs₂.symm) (congrArg (fun z => (E z).1) hs₁.symm)
  let M := A ∘ J
  have hM : ContDiff ℝ 3 M := hAc.comp J.contDiff
  have hMb (x : Pos) (j : ℕ) (hj : 1 ≤ j) (hj₂ : j ≤ 2) : ‖iteratedFDeriv ℝ j M x‖ ≤ B^j := by
    have hjc : (j : ℕ∞ω) ≤ 3 := by exact_mod_cast (hj₂.trans (by decide : 2 ≤ 3))
    have he := norm_iteratedFDeriv_affine_le A J 0 j (hAc.of_le hjc) x
    simp only [add_zero] at he
    refine he.trans ((mul_le_mul (hAb (J x) j hj (by omega)) (pow_le_one₀ (norm_nonneg _) hJ)
      (by positivity) hC).trans ?_)
    rw [mul_one]
    exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))
  have hUeq : (fun x : Pos => pinc F L (z.1-R • x,z.2) u w)=H ∘ M := funext hshift
  change ContDiff ℝ 2 (fun x : Pos => pinc F L (z.1-R • x,z.2) u w) ∧ _
  rw [hUeq]
  refine ⟨hHs.1.comp (hM.of_le (by norm_num)),?_⟩
  intro x j hj
  have hjc : (j : ℕ∞ω) ≤ 2 := by exact_mod_cast hj
  have he := norm_iteratedFDeriv_comp_le hHs.1 (hM.of_le (by norm_num)) hjc x
    (fun i hi => hHs.2 (M x) i (hi.trans hj)) (fun i hi hj' => hMb x i hi (hj'.trans hj))
  refine he.trans ?_
  have hCP : 0 ≤ C*τ := mul_nonneg hC hτ.le
  have hD : C*τ*‖d‖ ≤ C*τ*‖w‖ := mul_le_mul_of_nonneg_left hd hCP
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _))
    (by unfold B; positivity)).trans ?_
  have hB₀ : 1 ≤ B := le_max_left _ _
  have hBC : C ≤ B := le_max_right _ _
  have hcoef : (j.factorial:ℝ)*C*B^j ≤ K := by
    have hBnon : 0 ≤ B := zero_le_one.trans hB₀
    have hc := mul_le_mul_of_nonneg_right (show (j.factorial:ℝ) ≤ 2 by interval_cases j <;> norm_num [Nat.factorial]) hC
    have hb3 : B^j ≤ (B+1)^2 := (pow_le_pow_left₀ hBnon (by linarith) j).trans
      (pow_le_pow_right₀ (by linarith) hj)
    calc
      _  ≤  (2*(B+1))*(B+1)^2 := mul_le_mul (hc.trans (by linarith)) hb3 (by positivity) (by positivity)
      _ = _ := by unfold K; ring
  linear_combination τ*‖w‖*hcoef

end ChaosF.S7
