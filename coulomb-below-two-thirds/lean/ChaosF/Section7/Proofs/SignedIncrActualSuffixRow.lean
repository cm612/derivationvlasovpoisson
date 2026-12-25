module

public import ChaosF.Section7.Proofs.SignedIncrImpulseProbeJets
public import ChaosF.Section7.Proofs.SignedIncrSuffixJetRow
public import ChaosF.Section7.Proofs.SignedIncrWideShift
public import ChaosF.Section7.Proofs.SignedClippedImpulse

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric S6 ChaosF.Proofs
open scoped ContDiff

/-- The actual force-difference row for one varied offset, with its
complete two-jet bound before summing sources. -/
theorem signed_incr_actual_suffix_row (Cf pad : ℝ) (hCf : 0 ≤ Cf) (hpad : 0<pad) (Bs : ℕ → ℝ) :
    ∃ K K₀ : ℝ, 0<K ∧ 0<K₀ ∧ ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (T cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    {Λ : ℝ} (hL : L.Ok F Λ) (ho : L.Outer)
    (hτ : 0<scTau N) (hτs : scTau N ≤ min 1 (pad/2))
    (hR : 0<scRf N) (hRτ : scRf N ≤ scTau N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hsmall : 2*K₀*scTau N*T0 L ≤ scRf N)
    (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ l, ‖ξ l‖ ≤ 1)
    (e i k : Fin N) (t : ℝ) (ht : t ∈ Icc L.I.b L.T'),
    let Z := signedIncrRawProbe Zh ξ e
    let U := fun x l u => Uhat F L χ Zh (Z x) l u
    let Y := fun x u => (F.rel L.I.a (Z x) i k u).1
    let G := fun x => ∫ u in L.I.b..t, (t-u) •
      (F.KR (Y x u+U x i u-U x k u)-F.KR (Y x u))
    let v := ‖Jhat F L χ Zh i‖+‖Jhat F L χ Zh k‖
    let W := fun u => ((scRf N+‖(F.rel L.I.a Zh i k u).1‖)^3)⁻¹
    ContDiffOn ℝ 2 G (ball 0 3) ∧ ∀ x ∈ ball (0:Pos) 3, ∀ j  ≤  (2:ℕ),
      ‖iteratedFDeriv ℝ j G x‖  ≤  K*scTau N^2*v*(∫ u in Icc L.I.b L.T',W u) := by
  obtain ⟨C,hC,hPath⟩ := signed_incr_reference_probe_jets Cf pad hCf hpad
  obtain ⟨C₀,hC₀,hImpulse⟩ := signed_incr_impulse_probe_jets Cf hCf
  let A := max 0 (Bs 1)+max 0 (Bs 2)+max 0 (Bs 3)
  let M := 2*C+2
  let K₁ := 2*A*(1+(13:ℝ))^3*M^2
  let K := 1+4*K₁*C₀
  refine ⟨K,C₀,by unfold K K₁ A M; positivity,hC₀,?_⟩
  intro F N L χ P T cf h Λ hL ho hτ hτs hR hRτ hexp hsmall Zh ξ hξ e i k t ht
  let Z := signedIncrRawProbe Zh ξ e
  let X := fun u => (F.rel L.I.a Zh i k u).1
  let Y := fun u x => (F.rel L.I.a (Z x) i k u).1
  let Q := fun u x => Uhat F L χ Zh (Z x) i u-Uhat F L χ Zh (Z x) k u
  let S := ball (0:Pos) 3
  let J := Icc L.I.b L.T'
  let Jt := Icc L.I.b t
  let τ := scTau N
  let R := scRf N
  let v := ‖Jhat F L χ Zh i‖+‖Jhat F L χ Zh k‖
  let W := fun u => ((R+‖X u‖)^3)⁻¹
  let m := fun u => t-u
  let μ := volume.restrict Jt
  let κ := signedIncrSuffixClamp L
  let Y₀ := fun u => Y (κ u)
  let Q₀ := fun u => Q (κ u)
  have hκ (u : ℝ) : κ u ∈ J := ⟨le_max_left _ _,max_le hL.suffix (min_le_left _ _)⟩
  have hJ : Jt⊆J := Icc_subset_Icc le_rfl ht.2
  have hJ₀ : J⊆Icc L.I.a F.θ := Icc_subset_Icc hL.order hL.stop
  have hJF : J⊆Icc F.α F.θ := Icc_subset_Icc (hL.start.trans hL.order) hL.stop
  have hR1 : R ≤ 1 := hRτ.trans (hτs.trans (min_le_left _ _))
  have hC₁ : 0 ≤ K₁ := by unfold K₁ A; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hT : 0 ≤ T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hJcap (l : Fin N) : ‖Jhat F L χ Zh l‖ ≤ T0 L :=
    (signed_rproj_norm _ hT _).trans_le (min_le_left _ _)
  have hV : C₀*τ*v  ≤  R := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add (hJcap i) (hJcap k)) (mul_nonneg hC₀.le hτ.le)
    exact hh.trans (by dsimp [τ,R] at *; linarith)
  have hYP (u : ℝ) (hu : u ∈ J) :
      ContDiff ℝ 2 (Y u) ∧ ∀ x, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        ‖iteratedFDeriv ℝ j (Y u) x‖ ≤ 2*C*R^j := by
    obtain ⟨hi,hib⟩ := hPath h hτs hR.le Zh ξ e i u (hJ₀ hu)
    obtain ⟨hk,hkb⟩ := hPath h hτs hR.le Zh ξ e k u (hJ₀ hu)
    refine ⟨hi.sub hk,?_⟩
    intro x j hj hj₂
    change ‖iteratedFDeriv ℝ j (fun x => (F.path L.I.a (Z x) i u).1-
      (F.path L.I.a (Z x) k u).1) x‖ ≤ _
    rw [fun_iteratedFDeriv_sub_apply (hi.of_le (by exact_mod_cast hj₂)).contDiffAt
      (hk.of_le (by exact_mod_cast hj₂)).contDiffAt]
    exact (norm_sub_le _ _).trans ((add_le_add (hib x j hj hj₂) (hkb x j hj hj₂)).trans_eq (by ring))
  have hQP (u : ℝ) (hu : u ∈ J) :
      ContDiff ℝ 2 (Q u) ∧ ∀ x, ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j (Q u) x‖ ≤ C₀*τ*v := by
    obtain ⟨hi,hib⟩ := hImpulse L χ P Bs T pad cf h hL ho hτ hτs hR.le hRτ Zh ξ e i u hu
    obtain ⟨hk,hkb⟩ := hImpulse L χ P Bs T pad cf h hL ho hτ hτs hR.le hRτ Zh ξ e k u hu
    refine ⟨hi.sub hk,?_⟩
    intro x j hj
    change ‖iteratedFDeriv ℝ j (fun x => Uhat F L χ Zh (Z x) i u-
      Uhat F L χ Zh (Z x) k u) x‖ ≤ _
    rw [fun_iteratedFDeriv_sub_apply (hi.of_le (by exact_mod_cast hj)).contDiffAt
      (hk.of_le (by exact_mod_cast hj)).contDiffAt]
    exact (norm_sub_le _ _).trans ((add_le_add (hib x j hj) (hkb x j hj)).trans_eq (by unfold v τ; ring))
  have hclose (u : ℝ) (hu : u ∈ Jt) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) (x : Pos) (hx : x ∈ S) :
      ‖Y₀ u x+θ • Q₀ u x-X u‖ ≤ 13*R := by
    have hx' : ‖x‖ ≤ 3 := (by simpa [S,mem_ball,dist_zero_right] using hx : ‖x‖<3).le
    have hξ' (k : Fin N) : ‖Function.update ξ e x k‖ ≤ 3 := by
      by_cases hk : k=e
      · subst k
        simpa using hx'
      · rw [Function.update_of_ne hk]
        exact (hξ k).trans (by norm_num)
    have hYc := (norm_fst_le _).trans (signed_incr_wide_shift_bound L.I.a P Bs T pad Cf cf h hexp
      Zh (Function.update ξ e x) 3 (by norm_num) hξ' i k u (hJF (hJ hu)))
    have hQc := (hQP u (hJ hu)).2 x 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at hQc
    unfold Y₀ Q₀ κ
    rw [signed_incr_suffix_clamp_eq L u (hJ hu),show Y u x+θ • Q u x-X u =
      (Y u x-X u)+θ • Q u x by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hθ.1]
    exact (add_le_add hYc ((mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans
      (hQc.trans hV))).trans_eq (by unfold R; ring)
  have hMp (u : ℝ) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) (x : Pos) (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (fun x => R⁻¹ • (Y₀ u x+θ • Q₀ u x)) x‖ ≤ M^j := by
    have hy := (hYP (κ u) (hκ u)).1.of_le (show (j:ℕ∞ω) ≤ 2 by exact_mod_cast hj₂)
    have hq := (hQP (κ u) (hκ u)).1.of_le (show (j:ℕ∞ω) ≤ 2 by exact_mod_cast hj₂)
    change ‖iteratedFDeriv ℝ j (fun x => R⁻¹ • (Y (κ u) x+θ • Q (κ u) x)) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hy.add (hq.const_smul θ)).contDiffAt,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      fun_iteratedFDeriv_add_apply hy.contDiffAt (hq.const_smul θ).contDiffAt,
      iteratedFDeriv_const_smul_apply' hq.contDiffAt]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hR.le)).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hθ.1]
    have hQj := (hQP (κ u) (hκ u)).2 x j hj₂
    have hYj := (hYP (κ u) (hκ u)).2 x j hj₁ hj₂
    have hRj : R^j ≤ R := by interval_cases j <;> norm_num <;> nlinarith [mul_le_mul_of_nonneg_left hR1 hR.le]
    calc
      _  ≤  R⁻¹*(2*C*R+R) := mul_le_mul_of_nonneg_left (add_le_add
        (hYj.trans (mul_le_mul_of_nonneg_left hRj (by positivity)))
        ((mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans (hQj.trans hV))) (inv_nonneg.mpr hR.le)
      _ = 2*C+1 := by rw [show 2*C*R+R=R*(2*C+1) by ring,←mul_assoc,inv_mul_cancel₀ hR.ne',one_mul]
      _  ≤  M^j := (by unfold M; linarith : 2*C+1 ≤ M).trans
        (le_self_pow₀ (by unfold M; linarith) (by omega))
  have hμ : ∀ᵐ u ∂μ, u ∈ Jt := ae_restrict_mem measurableSet_Icc
  have hpμ : ∀ᵐ u ∂μ, u ∈ J := hμ.mono fun u hu => hJ hu
  have hwm : Integrable W μ :=
    (guard_B_int L.I.a Zh P Bs T pad Cf cf h i k hR).mono_set (hJ.trans hJF)
  have hmτ : ∀ᵐ u ∂μ, |m u| ≤ τ := by
    filter_upwards [hμ] with u hu
    unfold m
    rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
    have hh := hL.suffix_len
    rw [ho.2.2.1] at hh
    change t-u ≤ scTau N
    linarith [hu.1,ht.2,hL.order]
  have hbound := signed_incr_suffix_jet_row R 13 M (C₀*τ*v) τ h.ok.trunc hR
    (by norm_num) (by unfold M; linarith) (by positivity) hτ.le S isOpen_ball μ X Y₀ Q₀ m
    (fun u => (hYP (κ u) (hκ u)).1) (fun u => (hQP (κ u) (hκ u)).1)
    (hμ.mono fun u hu θ hθ x hx => hclose u hu θ hθ x hx)
    (Filter.Eventually.of_forall fun u θ hθ x _ j hj hj' => hMp u θ hθ x j hj hj')
    (Filter.Eventually.of_forall fun u x _ j hj => (hQP (κ u) (hκ u)).2 x j hj)
    hmτ hwm
    (fun x hx j hj => signed_incr_raw_suffix_jet_measurable L χ Z
      (signed_incr_raw_probe_continuous Zh ξ e) Zh i k P Bs T pad Cf cf h hL Y₀ Q₀
      (fun u hu => by unfold Y₀ κ; rw [signed_incr_suffix_clamp_eq L u hu])
      (fun u hu => by unfold Q₀ κ; rw [signed_incr_suffix_clamp_eq L u hu])
      (fun u _ => (hYP (κ u) (hκ u)).1) (fun u _ => (hQP (κ u) (hκ u)).1)
      m (measurable_const.sub measurable_id) x j hj μ hpμ)
  have he : (fun x => ∫ u, m u • (F.KR (Y₀ u x+Q₀ u x)-F.KR (Y₀ u x)) ∂μ) =
      fun x => ∫ u in L.I.b..t,(t-u) • (F.KR (Y u x+Uhat F L χ Zh (Z x) i u-
        Uhat F L χ Zh (Z x) k u)-F.KR (Y u x)) := by
    funext x
    rw [intervalIntegral.integral_of_le ht.1,←integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    unfold Y₀ Q₀ Q m κ
    dsimp only
    rw [signed_incr_suffix_clamp_eq L u (hJ hu)]
    congr 2
    abel
  dsimp only at hbound
  rw [he] at hbound
  refine ⟨hbound.1,fun x hx j hj => ?_⟩
  dsimp only
  have hh := hbound.2 x hx j hj
  have hbig : IntegrableOn W J := (guard_B_int L.I.a Zh P Bs T pad Cf cf h i k hR).mono_set hJF
  have hmon : (∫ u,W u ∂μ) ≤ ∫ u in J,W u := setIntegral_mono_set hbig
    (ae_of_all _ fun _ => by unfold W; positivity) (ae_of_all _ fun _ hu => hJ hu)
  have h₀ : 0 ≤ ∫ u in J,W u := integral_nonneg (fun _ => by unfold W; positivity)
  refine hh.trans ((mul_le_mul_of_nonneg_left hmon (by positivity)).trans ?_)
  have hp : (2:ℝ)^j ≤ 4 := by interval_cases j <;> norm_num
  have hcoef : τ*K₁*2^j*(C₀*τ*v) ≤ K*τ^2*v := by
    calc
      _  ≤  τ*K₁*4*(C₀*τ*v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
      _  ≤  _ := by unfold K; nlinarith [mul_nonneg (sq_nonneg τ) hv]
  exact mul_le_mul_of_nonneg_right hcoef h₀

end ChaosF.S7
