module
public import ChaosF.Section7.Proofs.SignedIncrAffineMarkerJets
public import ChaosF.Section7.Proofs.SignedIncrProdOpenJets
public import ChaosF.Section7.Proofs.SignedIncrAmplitudeProduct
public import ChaosF.Section6.Proofs.FrozenMeanCompactJets

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped ContDiff

noncomputable def signedIncrAffineMark {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (Em : ℝ → ℝ) (i j : Fin N) : ℝ :=
  ∏ k ∈ (Finset.univ.erase i).erase j, (1-signedIncrAffineMarker (F:=F) s Zh ξ Em i k)*
    (1-signedIncrAffineMarker (F:=F) s Zh ξ Em j k)

/-- The affine marker product has two controlled derivatives. On the
radius-three probe ball, only labels in the two coarse components
can contribute a nonconstant factor. -/
theorem signed_incr_affine_mark_jets (P : Prof) (hP : P.Ok) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos), (∀ k,‖ξ k‖ ≤ 1) →
    ∀ (Bs : ℕ → ℝ) (T pad Cf cf : ℝ), F.Setup s P Bs T pad Cf cf N →
    ∀ (R A Λ : ℝ), R=scRf N → 0<R → 8 ≤ A → 0 ≤ Λ →
    ∀ (S : Finset (Fin N)), F.Coarse s Zh A Λ S →
    ∀ (Em : ℝ → ℝ), (∀ t, Em t ∈ Icc (0:ℝ) 1) →
    ∀ (e i j : Fin N), i ∈ S → j ∈ S →
    let g := fun x => signedIncrAffineMark (F:=F) s Zh (Function.update ξ e x) Em i j
    ContDiffOn ℝ 2 g (ball (0:Pos) 3) ∧ (∀ x,g x ∈ Icc (0:ℝ) 1) ∧
      ∀ x ∈ ball (0:Pos) 3, ∀ k ≤ (2:ℕ), ‖iteratedFDeriv ℝ k g x‖ ≤ C*(1+Λ^2)^2 := by
  classical
  let b := fun x : Pos => P.ψm (-x)
  have hb : ContDiff ℝ 2 b := (hP.ψm.smooth.of_le (by norm_num)).comp contDiff_id.neg
  obtain ⟨D,hD,hDb⟩ := frozen_uniform_jet_on_compact b (closedBall 0 1) (isCompact_closedBall _ _) 2 2
    le_rfl (fun x _ => hb.contDiffAt)
  have hDj (x : Pos) (j : ℕ) (hj : j ≤ 2) : ‖iteratedFDeriv ℝ j b x‖ ≤ D := by
    by_cases hx : x ∈ closedBall (0:Pos) 1
    · exact hDb x hx j hj
    · have he : b =ᶠ[nhds x] (fun _ => 0) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        have hn : (1:ℝ)<‖y‖ := by simpa [mem_closedBall,dist_zero_right] using hy
        exact hP.ψm.support _ (by rw [norm_neg]; linarith)
      rw [(he.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
      simpa using hD
  let H := D*volume.real (closedBall (0:Pos) 4)
  have hH : 0 ≤ H := by unfold H; positivity
  let B := 1+H+H^2
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨4*B^2,by positivity,?_⟩
  intro F N s Zh ξ hξ Bs T pad Cf cf h R A Λ hR hr hA hΛ S hS Em hEm e i j hi hj
  let U := ball (0:Pos) 3
  let I := (Finset.univ.erase i).erase j
  let f (l k : Fin N) (x : Pos) := 1-signedIncrAffineMarker (F:=F) s Zh (Function.update ξ e x) Em l k
  let p (l : Fin N) := fun x => ∏ k ∈ I,f l k x
  have hpF : F.P.Ok := h.prof.symm ▸ hP
  have hψ : F.P.ψm=P.ψm := congrArg Prof.ψm h.prof
  have hf (l k : Fin N) (x : Pos) : f l k x ∈ Icc (0:ℝ) 1 := by
    have hh := pi_markerW_bounds Em hEm F.P.ωm hpF.ωm.2.1 F.P.ψm hpF.ψm.nonneg hpF.ψm.one
      (fun t => (F.rel s Zh l k t).1+scRf N • ((Function.update ξ e x) k-(Function.update ξ e x) l))
      (scRf N) F.α F.θ
    exact ⟨sub_nonneg.mpr hh.2,sub_le_self _ hh.1⟩
  have hfc (l k : Fin N) (hlk : l ≠ k) := signed_incr_affine_marker_jets s Zh ξ e l k hlk Em hEm
    h.ok.order hpF D hD (by rw [hψ]; exact hDj)
  have hfc' (l k : Fin N) (hlk : l ≠ k) : ContDiffOn ℝ 2 (f l k) U :=
    contDiffOn_const.sub (hfc l k hlk).1
  have hfcut (l k : Fin N) (hlk : l ≠ k) (hk : k ∉ F.ccomp s Zh A l) :
      EqOn (f l k) (fun _ => 1) U := by
    intro x hx
    have hx' : ‖x‖ ≤ 3 := (by simpa [U,mem_ball,dist_zero_right] using hx : ‖x‖<3).le
    have hn : ¬(F.cgraph s Zh A).Adj l k := fun ha =>
      hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha.reachable⟩)
    let ξ' := Function.update ξ e x
    have hd : ‖ξ' k-ξ' l‖ ≤ 4 := by
      by_cases hk' : k=e
      · subst k
        simp only [ξ',Function.update_self,Function.update_of_ne hlk]
        linarith [norm_sub_le x (ξ l),hξ l]
      · by_cases hl' : l=e
        · subst l
          simp only [ξ',Function.update_self,Function.update_of_ne hk']
          linarith [norm_sub_le (ξ k) x,hξ k]
        · simp only [ξ',Function.update_of_ne hk',Function.update_of_ne hl']
          linarith [norm_sub_le (ξ k) (ξ l),hξ k,hξ l]
    have hh := signed_incr_marker_nonadj s Zh P Bs T pad Cf cf h hpF R A hR hr hA l k hlk hn Em
      (fun t => (F.rel s Zh l k t).1+scRf N • (ξ' k-ξ' l)) (fun t _ => by
        rw [add_sub_cancel_left,norm_smul,←hR,Real.norm_of_nonneg hr.le]
        exact (mul_le_mul_of_nonneg_left hd hr.le).trans_eq (by ring))
    change 1-signedIncrAffineMarker (F:=F) s Zh ξ' Em l k=1
    unfold signedIncrAffineMarker
    rw [←hR] at hh ⊢
    rw [hh,sub_zero]
  have hpb (l : Fin N) (x : Pos) : p l x ∈ Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg (fun _ _ => (hf _ _ _).1),
      Finset.prod_le_one₀ (fun _ _ => (hf _ _ _).1) (fun _ _ => (hf _ _ _).2)⟩
  have hrow (l : Fin N) (hl : l ∈ S) (hne : ∀ k ∈ I, l ≠ k) :
      ContDiffOn ℝ 2 (p l) U ∧ ∀ x ∈ U,∀ j ≤ (2:ℕ),‖iteratedFDeriv ℝ j (p l) x‖ ≤ B*(1+Λ^2) := by
    let J := I ∩ F.ccomp s Zh A l
    let c := fun x => ∏ k ∈ J,f l k x
    have he : EqOn (p l) c U := by
      intro x hx
      symm
      apply Finset.prod_subset Finset.inter_subset_left
      intro k hk hkJ
      exact hfcut l k (hne k hk) (fun hkc => hkJ (Finset.mem_inter.mpr ⟨hk,hkc⟩)) hx
    have hcc : ContDiffOn ℝ 2 c U := contDiffOn_prod
      (fun k hk => hfc' l k (hne k (Finset.mem_inter.mp hk).1))
    refine ⟨hcc.congr he,?_⟩
    intro x hx j hj
    have he' : p l =ᶠ[nhds x] c :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy => he hy
    rw [(he'.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
    have hD' (k : Fin N) (hk : k ∈ J) (v : ℕ) (hv : 1 ≤ v) (hv₂ : v ≤ 2) :
        ‖iteratedFDeriv ℝ v (f l k) x‖ ≤ H := by
      have hn := hne k (Finset.mem_inter.mp hk).1
      have hreg : ContDiffAt ℝ v _ x :=
        (((hfc l k hn).1).of_le (by exact_mod_cast hv₂)).contDiffAt (isOpen_ball.mem_nhds hx)
      unfold f
      rw [fun_iteratedFDeriv_sub_apply contDiffAt_const hreg,iteratedFDeriv_const_of_ne (by omega : v ≠ 0),
        Pi.zero_apply,zero_sub,norm_neg]
      exact (hfc l k hn).2 x hx v hv hv₂
    obtain ⟨hc₀,hc₁,hc₂⟩ := signed_incr_prod_open_jets J (f l) U isOpen_ball x hx
      (fun _ => H) (fun _ => H)
      (fun k hk => hfc' l k (hne k (Finset.mem_inter.mp hk).1))
      (fun k _ => by rw [abs_of_nonneg (hf l k x).1]; exact (hf l k x).2)
      (fun k hk => hD' k hk 1 le_rfl (by norm_num)) (fun k hk => hD' k hk 2 (by norm_num) le_rfl)
    have hcard : (J.card:ℝ) ≤ Λ :=
      (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : J ⊆ F.ccomp s Zh A l) :
        (J.card:ℝ) ≤ (F.ccomp s Zh A l).card).trans (hS.comp l hl)
    have hsum : (∑ _ ∈ J,H) ≤ H*Λ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hcard hH
    have h₁ : Λ ≤ 1+Λ^2 := by nlinarith [sq_nonneg (Λ-1)]
    have h₂ : Λ^2 ≤ 1+Λ^2 := by linarith
    interval_cases j
    · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      exact hc₀.trans (by unfold B; nlinarith)
    · exact (hc₁.trans hsum).trans (by unfold B; nlinarith [mul_le_mul_of_nonneg_left h₁ hH])
    · exact (hc₂.trans (add_le_add (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hH) hsum 2) hsum)).trans
        (by unfold B; rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left h₁ hH,
          mul_le_mul_of_nonneg_left h₂ (sq_nonneg H)])
  obtain ⟨hpi,hpiJ⟩ := hrow i hi (fun k hk => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm)
  obtain ⟨hpj,hpjJ⟩ := hrow j hj (fun k hk => (Finset.mem_erase.mp hk).1.symm)
  have heq : (fun x => signedIncrAffineMark (F:=F) s Zh (Function.update ξ e x) Em i j) =
      fun x => p i x*p j x := by funext x; simp [signedIncrAffineMark,p,f,I,Finset.prod_mul_distrib]
  dsimp only
  let K : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hK : ‖K‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  obtain ⟨hp,hpJ⟩ := signed_incr_bilinear_jet_budget K (p i) (p j) U isOpen_ball
    (B*(1+Λ^2)) (B*(1+Λ^2)) (by positivity) (by positivity) hpi hpj hpiJ hpjJ
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    exact hp
  · intro x
    rw [congrFun heq x]
    exact ⟨mul_nonneg (hpb i x).1 (hpb j x).1,
      mul_le_one₀ (hpb i x).2 (hpb j x).1 (hpb j x).2⟩
  intro x hx k hk
  rw [heq]
  refine (hpJ x hx k hk).trans ?_
  calc
    _ ≤ 4*1*(B*(1+Λ^2))*(B*(1+Λ^2)) := by gcongr
    _ = _ := by ring

end ChaosF.S7
