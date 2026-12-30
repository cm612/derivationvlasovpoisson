module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.LightFarMoments
public import ChaosF.Section5.Proofs.LightFarGridProbability
public import ChaosF.Section5.Proofs.LightFarTruncation
public import ChaosF.Section5.Proofs.LightPath
public import ChaosF.Section5.Proofs.LightTimeGrid

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- The deterministic space-time catalogue for one nominal step. -/
abbrev LightFarKey (N : ℕ) := (lightGrid N) × Fin (N^10+1)

noncomputable def lightFarSlow {N : ℕ} (χ : ℝ→ℝ) (E : Env) (h b : ℝ)
    (k : ℕ) (u : ℝ) (x : Pos) (z : Phase) : Pos :=
  if ‖z.2‖≤logScale N^2 then
    charge N • lightFarShell χ (E.K N) h k (x-(E.φ u b z).1)
  else 0

theorem light_far_key_card (N : ℕ) (hN : 2≤N) :
    (Fintype.card (LightFarKey N):ℝ) ≤ (N:ℝ)^56 := by
  have hNR : (2:ℝ)≤N := by exact_mod_cast hN
  have h1 : (N:ℝ)^10+1 ≤ (N:ℝ)^11 := by
    rw [show (11:ℕ)=10+1 by norm_num,pow_add,pow_one]
    have hp : 1≤(N:ℝ)^10 := one_le_pow₀ (by linarith)
    nlinarith [mul_nonneg (show 0≤(N:ℝ)-2 by linarith) (show 0≤(N:ℝ)^10 by positivity)]
  simp only [LightFarKey,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  exact (mul_le_mul (light_grid_card N hN) h1 (by positivity) (by positivity)).trans_eq (by ring)

/-- Actual slow-source shell has the conditional bounds of the full
shell, and its initial spatial support is contained in a ball of
radius (2+L²+Cf)y, uniformly on the nominal interval. -/
theorem light_far_slow_facts {χ : ℝ→ℝ} (hχ : RadialCutoff χ)
    {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (hε : 0<E.ε N) {h b u : ℝ} (hh : 0<h) (hh1 : h≤1)
    (hb : b∈paddedWindow E.T pad) (hc : b-h∈paddedWindow E.T pad)
    (hu : u∈Icc (b-h) b) (k : ℕ) (hy : h≤lightFarRadius k) (x : Pos) :
    let y := lightFarRadius k
    let A := lightFarSlow (N:=N) χ E h b k u x
    let C := (Cf*∫ v : Pos,Real.exp (-(cf*‖v‖)))*RepulsiveChaos.spatialBallConstant
    Measurable A ∧ (∀ z,‖A z‖≤4*charge N/y^2) ∧
      (∀ z,A z≠0→‖z.1-x‖≤(2+logScale N^2+Cf)*y) ∧
      ‖∫ z,A z ∂(RepulsiveChaos.markLaw E.f b)‖≤32*C*charge N*y ∧
      (∫ z,‖A z‖^2 ∂(RepulsiveChaos.markLaw E.f b))≤128*C*charge N^2/y := by
  intro y A C
  let μ := RepulsiveChaos.markLaw E.f b
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData b hb).1
  have huW := (ordConnected_Ioo).out hc hb hu
  obtain ⟨hm,hcap,hmean,hvar⟩ := light_far_shell_moments hχ hE hε hh hb huW k hy x
  let S := {z : Phase|‖z.2‖≤logScale N^2}
  have hS : MeasurableSet S := measurableSet_le continuous_snd.norm.measurable measurable_const
  let F := fun z : Phase=>charge N • lightFarShell χ (E.K N) h k (x-(E.φ u b z).1)
  have hA : A=S.indicator F := by
    funext z
    by_cases hz : z∈S
    · simp [A,lightFarSlow,F,indicator_of_mem hz,show ‖z.2‖≤logScale N^2 from hz]
    · simp [A,lightFarSlow,F,indicator_of_notMem hz,show ¬‖z.2‖≤logScale N^2 from hz]
  obtain ⟨ha,hbnd,hmn,hv⟩ := light_slow_truncation μ S hS F hm
    (4*charge N/y^2) (32*C*charge N*y) (128*C*charge N^2/y)
    (by unfold charge; positivity) hcap hmean hvar
  rw [←hA] at ha hbnd hmn hv
  refine ⟨ha,hbnd,?_,hmn,hv⟩
  intro z hz
  have hzslow : ‖z.2‖≤logScale N^2 := by
    by_contra h
    exact hz (by simp [A,lightFarSlow,h])
  have hcl : ‖x-(E.φ u b z).1‖≤2*y := by
    by_contra! h
    have he := (light_far_shell_bound hχ hE.cut hε hh k hy (x-(E.φ u b z).1)).2 h.le
    exact hz (by simp [A,lightFarSlow,hzslow,Env.K,he])
  have hdisp := coef_endpoint_displacement hE hh hh1 hb hc z u hu
  have hCf := hE.data.C_pos
  have hs := mul_le_mul_of_nonneg_right (add_le_add_right hzslow Cf) hh.le
  have hs' := mul_le_mul_of_nonneg_left hy (show 0≤logScale N^2+Cf by positivity)
  have he : z.1-x= -((E.φ u b z).1-z.1)-(x-(E.φ u b z).1) := by abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  linarith only [hcl,hdisp,hs,hs']

/-- The fixed-space/time slow-source event, specialised to the
actual reference shell. There is no velocity truncation on the
receiving side of this grid estimate. -/
theorem light_far_shell_event {χ : ℝ→ℝ} (hχ : RadialCutoff χ)
    {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (hε : 0<E.ε N) {h b : ℝ} (hh : 0<h) (hh1 : h≤1)
    (hb : b∈paddedWindow E.T pad) (hc : b-h∈paddedWindow E.T pad)
    (k : ℕ) (hy : h≤lightFarRadius k) (hy1 : lightFarRadius k≤1)
    (a B C : ℝ) (ha : 0<a) (hB : 0<B) (hC4 : 4≤C)
    (hC : 128*((Cf*∫ v : Pos,Real.exp (-(cf*‖v‖)))*RepulsiveChaos.spatialBallConstant)≤C)
    (hp : 1≤likelihoodScale N) :
    let y := lightFarRadius k
    let lam := min ((N:ℝ)*y*B^2) ((N:ℝ)*y^2*B)/(1000*C)
    let ρ := 3*(2+logScale N^2+Cf)*y
    let A := fun γ : LightFarKey N=>lightFarSlow (N:=N) χ E h b k
      (lightTimeGrid b h (N^10) γ.2) γ.1.val
    6*(N:ℝ)^56 ≤ Real.exp (lam/2) →
    2*(a+2)*likelihoodScale N/lam*y^3≤1 →
    ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f b N) G ∧
      ∀ w∈G,∃ M : Finset (LightFarKey N),(M.card:ℝ) ≤
        2000*C*(a+2)*likelihoodScale N*(1/((N:ℝ)*y*B^2)+1/((N:ℝ)*y^2*B)) ∧
        ∀ i,(∀ j∈M,ρ<‖i.1.val-j.1.val‖)→
          ‖∑ j : Fin N,(A i (w j)-∫ z,A i z ∂(RepulsiveChaos.markLaw E.f b))‖≤B := by
  intro y lam ρ A hΓ hsmall
  let μ := RepulsiveChaos.markLaw E.f b
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData b hb).1
  have hNR : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hq : charge N=1/(N:ℝ) := by simp [charge,one_div]
  have hy0 : 0<y := light_far_radius_pos k
  have hm : 0<N^10 := by positivity
  let C₀ := (Cf*∫ v : Pos,Real.exp (-(cf*‖v‖)))*RepulsiveChaos.spatialBallConstant
  have hC₀ : 0≤C₀ := by
    unfold C₀
    exact mul_nonneg (mul_nonneg hE.data.C_pos.le (integral_nonneg fun _=>Real.exp_nonneg _))
      (by unfold RepulsiveChaos.spatialBallConstant; positivity)
  have hf (γ : LightFarKey N) := light_far_slow_facts hχ hE hN hε hh hh1 hb hc
    (light_time_grid_mem b h hh (N^10) hm γ.2) k hy γ.1.val
  let ℓ := (2+logScale N^2+Cf)*y
  have hℓ : 0<ℓ := by unfold ℓ; positivity [hE.data.C_pos]
  have hρ : 2*ℓ<ρ := by
    have he : ρ=3*ℓ := by unfold ρ ℓ; ring
    rw [he]
    linarith
  have hcap (γ : LightFarKey N) (z : Phase) : ‖A γ z‖≤C/((N:ℝ)*y^2) := by
    have he := (hf γ).2.1 z
    rw [hq] at he
    refine he.trans ?_
    calc
      _ = 4/((N:ℝ)*y^2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hC4 (by positivity)
  have hvar (γ : LightFarKey N) : (N:ℝ)*∫ z,‖A γ z‖^2 ∂μ≤C/((N:ℝ)*y) := by
    have he := (hf γ).2.2.2.2
    rw [hq] at he
    refine (mul_le_mul_of_nonneg_left he hNR.le).trans ?_
    calc
      _ = 128*C₀/((N:ℝ)*y) := by change (N:ℝ)*(128*C₀*(1/(N:ℝ))^2/y)=_; field_simp [hNR.ne',hy0.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right hC (by positivity)
  have hmean (γ : LightFarKey N) : ‖∫ z,A γ z ∂μ‖≤C*y/(2*(N:ℝ)) := by
    have he := (hf γ).2.2.2.1
    rw [hq] at he
    refine he.trans ?_
    calc
      _ = (64*C₀)*y/(2*(N:ℝ)) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hy0.le) (by positivity)
  have hΓ' : 6*(Fintype.card (LightFarKey N):ℝ)≤Real.exp (lam/2) :=
    (mul_le_mul_of_nonneg_left (light_far_key_card N hN) (by norm_num)).trans hΓ
  obtain ⟨G,hG,hprob,hG'⟩ := light_far_grid_probability (show 0<N by omega)
    (fun γ : LightFarKey N=>γ.1.val) μ A (fun γ=>(hf γ).1)
    a (likelihoodScale N) y B C ℓ ρ ha hp hy0 hy1 hB (by linarith) hℓ.le hρ
    hcap (fun γ z hz=>(hf γ).2.2.1 z hz) hvar hmean hΓ' hsmall
  refine ⟨G,⟨hG,?_⟩,hG'⟩
  simpa only [RepulsiveChaos.productLaw,CoulombCutoff.productLaw,RepulsiveChaos.markLaw,CoulombCutoff.initialMeasure,μ,one_mul] using hprob

end ChaosF.Proofs
