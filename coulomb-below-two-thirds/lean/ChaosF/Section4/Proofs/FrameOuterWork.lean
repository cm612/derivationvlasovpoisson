module
public import ChaosF.Section4.Proofs.BaseLik
public import ChaosF.Section4.Proofs.FrameOuterExceptional
public import RepulsiveChaos.Likelihood.Outer.ExteriorIntegralTools
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelTime

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped Interval

/-- The path integral on any initial segment ending no later than the
stop, obtained from a single exceptional-length estimate. -/
theorem frame_outer_integral {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env}
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ} (hN : 2≤N)
    {B C : ℝ} (hB : 0<B) (hC : 0<C) (Z : Config N) :
    let p := likelihoodScale N
    let σ := General.stopTime (E.K N) E.f E.T (B*p) Z
    let L := fun t=>General.likelihood (E.K N) E.f t Z
    let Q := fun t=>scoreSumS E.s E.f (fun x=>E.K N x-nearK E χ N x) t (General.flow (E.K N) t Z)
    let A := {t | t∈Icc 0 σ ∧ 4*C*(p+max 0 (L t))< |Q t| }
    MeasurableSet A → volume A≤ENNReal.ofReal (Real.exp (-p)) →
    ∀ t∈Icc 0 σ, |∫ u in (0:ℝ)..t,Q u|≤
      (4*C)*(∫ u in (0:ℝ)..t,p+max 0 (L u))+(8*Cf*(N:ℝ)^4)*Real.exp (-p) := by
  intro p σ L Q A hA hvol t ht
  have hn : 1≤N := by omega
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<p := Real.rpow_pos_of_pos hn0 _
  have hK : General.FlowKernel (E.K N) := tested_core_flowKernel E.ζ hE.cut (Real.rpow_pos_of_pos hn0 _)
  have hstop := bl_stop_facts hK (mul_pos hB hp) hE.data hn
  have hsub : Icc 0 t⊆Icc 0 E.T := fun u hu=>⟨hu.1,hu.2.trans (ht.2.trans (hstop.2.1 Z).2)⟩
  have hQc : ContinuousOn Q (Icc 0 E.T) := (frame_outer_score_paths hχ hE N hN).2.1 Z
  have hLc : ContinuousOn L (Icc 0 E.T) := bl_lk_cont hK hE.data hn Z
  let H := fun u=>4*C*(p+max 0 (L u))
  have hHc : ContinuousOn H (Icc 0 E.T) :=
    continuousOn_const.mul (continuousOn_const.add (ContinuousOn.sup continuousOn_const hLc))
  have hQi : IntegrableOn Q (Icc 0 t) volume := (hQc.mono hsub).integrableOn_compact isCompact_Icc
  have hHi : IntegrableOn H (Icc 0 t) volume := (hHc.mono hsub).integrableOn_compact isCompact_Icc
  let A' := A∩Icc 0 t
  have hA'm : MeasurableSet A' := hA.inter measurableSet_Icc
  have hA's : A'⊆Icc 0 t := inter_subset_right
  have hA'v : volume A'≤ENNReal.ofReal (Real.exp (-p)) := (measure_mono inter_subset_left).trans hvol
  have hH0 (u : ℝ) (_hu : u∈Icc 0 t) : 0≤H u := mul_nonneg (by positivity) (add_nonneg hp.le (le_max_left _ _))
  have hg (u : ℝ) (hu : u∈Icc 0 t) (huA : u∉A') : |Q u|≤H u := by
    by_contra! hbad
    exact huA ⟨⟨⟨hu.1,hu.2.trans ht.2⟩,hbad⟩,hu⟩
  have hb (u : ℝ) (hu : u∈A') : |Q u|≤8*Cf*(N:ℝ)^4 :=
    (frame_outer_score_paths hχ hE N hN).2.2 Z u (hsub hu.2)
  have hi := RepulsiveChaos.outer_integral_exception ht.1
    (show 0≤8*Cf*(N:ℝ)^4 by have := hE.data.C_pos; positivity) (Real.exp_pos (-p)).le
    Q H hQi hHi A' hA'm hA's hA'v hH0 hg hb
  rw [intervalIntegral.integral_of_le ht.1,←integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le ht.1,←integral_Icc_eq_integral_Ioc]
  dsimp only [H] at hi
  rw [integral_const_mul] at hi
  exact hi

/-- Polynomial caps are negligible on the exponentially short set of
bad times. -/
theorem frame_outer_cap {N : ℕ} (hN : 2≤N) {Cf : ℝ}
    (hCf : 0<Cf) (hCN : 8*Cf≤(N:ℝ)) (hP : (N:ℝ)^6≤Real.exp (likelihoodScale N)) :
    (8*Cf*(N:ℝ)^4)*Real.exp (-likelihoodScale N)≤(N:ℝ)^(-(1/2:ℝ))*likelihoodScale N := by
  have hn : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hn0 : 0<(N:ℝ) := by linarith
  have hp : 1≤likelihoodScale N := Real.one_le_rpow hn (by norm_num [eta])
  have hb : (8*Cf*(N:ℝ)^4)*Real.exp (-likelihoodScale N)≤(N:ℝ)⁻¹ := by
    rw [Real.exp_neg,←div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    calc _ ≤ (N:ℝ)^5 := by nlinarith only [mul_le_mul_of_nonneg_right hCN (show 0≤(N:ℝ)^4 by positivity)]
      _ = (N:ℝ)⁻¹*(N:ℝ)^6 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
  calc _ ≤ (N:ℝ)⁻¹ := hb
    _ ≤ (N:ℝ)^(-(1/2:ℝ)) := by rw [←Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hp

/-- The frozen outer_work node, with confidence constants independent
of the stopping threshold B except for the large-N onset. -/
theorem frame_outer_work_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      productLaw E.f 0 N {Z₀ | ∃ t ∈ Icc 0 (General.stopTime (E.K N) E.f T (B * likelihoodScale N) Z₀),
          (N : ℝ) ^ (-c) * likelihoodScale N + C * (∫ u in (0 : ℝ)..t, (likelihoodScale N + max 0 (likelihood E.ζ E.β E.f u Z₀))) <
            |∫ u in (0 : ℝ)..t, scoreSumS E.s E.f (fun x => E.K N x - nearK E χ N x) u (particleFlow E.ζ E.β u Z₀)|} ≤ ENNReal.ofReal (Real.exp (-c * likelihoodScale N)) := by
  obtain ⟨C,hC,hOuter⟩ := frame_outer_test_proof χ hχ T pad Cf cf
  refine ⟨4*C,by positivity,fun B hB=>⟨1/2,by norm_num,?_⟩⟩
  let I := Fin (⌈B⌉₊+1)
  have ha (i : I) : (1:ℝ)≤(i.val:ℝ)+4 := by
    have hh : 0≤(i.val:ℝ) := by positivity
    linarith
  choose Ns hNs using fun i : I=>hOuter ((i.val:ℝ)+4) (by have := ha i; exact this)
  obtain ⟨N₁,h₁⟩ := polynomial_paid_by_confidence 1 (1/2) (by norm_num)
  obtain ⟨N₆,h₆⟩ := polynomial_paid_by_confidence 6 1 (by norm_num)
  let N₀ := Finset.univ.sup Ns + N₁+N₆ + ⌈B⌉₊+1+⌈T⌉₊+⌈8*Cf⌉₊
  refine ⟨N₀,?_⟩
  intro E hE hET N hNN hN
  have hp0 : 0<likelihoodScale N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  have h₁' := h₁ N (show N₁≤N by dsimp [N₀] at hNN; omega)
  have h₆' := h₆ N (show N₆≤N by dsimp [N₀] at hNN; omega)
  rw [pow_one] at h₁'
  have hcount : ((⌈B⌉₊+1:ℕ):ℝ)≤Real.exp (likelihoodScale N) := by
    have h : ⌈B⌉₊+1≤N := by dsimp [N₀] at hNN; omega
    exact (show ((⌈B⌉₊+1:ℕ):ℝ)≤(N:ℝ) by exact_mod_cast h).trans
      (h₁'.trans (Real.exp_le_exp.mpr (by linarith)))
  have htN : T≤(N:ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast (show ⌈T⌉₊≤N by dsimp [N₀] at hNN; omega))
  have hCfN : 8*Cf≤(N:ℝ) := (Nat.le_ceil (8*Cf)).trans (by exact_mod_cast (show ⌈8*Cf⌉₊≤N by dsimp [N₀] at hNN; omega))
  have ht (i : I) (t : ℝ) (ht : t∈Icc 0 E.T) := hNs i E hE hET N
      ((Finset.le_sup (f:=Ns) (Finset.mem_univ i)).trans (show Finset.univ.sup Ns≤N by dsimp [N₀] at hNN; omega))
      hN t (hET ▸ ht)
  obtain ⟨G,hG,hGbad,hGlen⟩ := frame_outer_exceptional hχ hE hN hB hC hcount ht
  have hsmall := frame_outer_cap hN hE.data.C_pos hCfN (by simpa only [one_mul] using h₆')
  rw [←hET]
  refine (measure_mono (show _⊆Gᶜ from ?_)).trans (hGbad.trans ?_)
  · intro Z hZ
    intro hZG
    obtain ⟨t,ht,hbad⟩ := hZ
    obtain ⟨hA,hvol⟩ := hGlen Z hZG
    have hgood := frame_outer_integral hχ hE hN hB hC Z hA hvol t ht
    change |∫ u in (0:ℝ)..t, scoreSumS E.s E.f (fun x=>E.K N x-nearK E χ N x) u (particleFlow E.ζ E.β u Z)| ≤
      4*C*(∫ u in (0:ℝ)..t,likelihoodScale N+max 0 (likelihood E.ζ E.β E.f u Z))+
        8*Cf*(N:ℝ)^4*Real.exp (-likelihoodScale N) at hgood
    exact (not_lt_of_ge (hgood.trans (by linarith only [hsmall]))) hbad
  · apply ENNReal.ofReal_le_ofReal
    calc _ ≤ Real.exp ((1/2)*likelihoodScale N)*Real.exp (-likelihoodScale N) :=
      mul_le_mul_of_nonneg_right ((hET ▸ htN).trans h₁') (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add]; congr 1; ring

end ChaosF.Proofs
