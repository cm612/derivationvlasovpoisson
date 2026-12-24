module

public import RepulsiveChaos.Restart.Shell.Taylor.LagRemainder
public import RepulsiveChaos.Restart.Shell.Taylor.LagCost
public import RepulsiveChaos.Restart.Shell.Taylor.LagGradGood
public import RepulsiveChaos.Restart.Shell.Taylor.Centred
public import RepulsiveChaos.Restart.Shell.Taylor.FlowDisplacement
public import RepulsiveChaos.Restart.Shell.Taylor.SliceDiff
public import RepulsiveChaos.Restart.Shell.Taylor.LagGrad

/-! ST11: second-order remainder of the shell primitive, almost everywhere on the product of the
mark law.  The exceptional set is measurable (joint continuity of the clamped flow and Fubini), and
its section in the second mark is null by the first conjunct of `shellGradient_eq_integral`, so the
pointwise bound of TS5 (with the lag integration of TS7) holds for almost every pair. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- Integral form of a pointwise bound on a set of finite measure. -/
lemma shell_lag_integral_bound {X Y Z W cc : ℝ → ℝ} {I : Set ℝ} {B : ℝ}
    (hX : IntegrableOn X I) (hY : IntegrableOn Y I) (hZ : IntegrableOn Z I)
    (hW : IntegrableOn W I) (hc : IntegrableOn cc I) (hB : 0 ≤ B)
    (hpt : ∀ᵐ u ∂(volume.restrict I), |X u - Y u - Z u - W u| ≤ B * cc u) :
    |(∫ u in I, X u) - (∫ u in I, Y u) - (∫ u in I, Z u) - (∫ u in I, W u)| ≤
      B * ∫ u in I, cc u := by
  have hXY : IntegrableOn (fun u => X u - Y u) I := hX.sub hY
  have hXYZ : IntegrableOn (fun u => X u - Y u - Z u) I := hXY.sub hZ
  have e1 : (∫ u in I, (X u - Y u - Z u - W u)) = (∫ u in I, (X u - Y u - Z u)) - ∫ u in I, W u :=
    integral_sub hXYZ hW
  have e2 : (∫ u in I, (X u - Y u - Z u)) = (∫ u in I, (X u - Y u)) - ∫ u in I, Z u :=
    integral_sub hXY hZ
  have e3 : (∫ u in I, (X u - Y u)) = (∫ u in I, X u) - ∫ u in I, Y u := integral_sub hX hY
  have hI : (∫ u in I, (X u - Y u - Z u - W u)) =
      (∫ u in I, X u) - (∫ u in I, Y u) - (∫ u in I, Z u) - (∫ u in I, W u) := by
    rw [e1, e2, e3]
  have hb : ‖∫ u in I, (X u - Y u - Z u - W u)‖ ≤ ∫ u in I, B * cc u :=
    norm_integral_le_of_norm_le (hc.const_mul B) (by
      filter_upwards [hpt] with u hu
      rw [Real.norm_eq_abs]
      exact hu)
  rw [integral_const_mul, Real.norm_eq_abs] at hb
  rw [← hI]
  exact hb

/-- Pointwise-in-the-pair bound: the TS5 bound integrated over the lag interval, with the TS6
identity for both marks and the TS7 cost. -/
lemma shell_pair_taylor_bound {δ : ℝ} {N : ℕ} {late : Bool} {sh : RestartShell}
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {t ball B5 : ℝ} (hB5 : 0 ≤ B5)
    (hcharge : 0 < charge N) (z z' e e' : Phase)
    (hgood : ∀ᵐ u ∂(volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late))),
      ‖relRefPos φ t u z z'‖ ≠ coreRadius δ N)
    (hgood' : ∀ᵐ u ∂(volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late))),
      ‖relRefPos φ t u z' z‖ ≠ coreRadius δ N)
    (hV : ∀ a b : Phase, (∀ᵐ u ∂(volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late))),
        ‖relRefPos φ t u a b‖ ≠ coreRadius δ N) → ∀ g : Phase,
      IntegrableOn (fun u => (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u a b g)
        (Icc (lagStart δ N late) (lagEnd δ N late)) volume ∧
      shellGradient δ N late sh f φ t a b g =
        charge N*∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
          (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u a b g)
    (hint : ∀ p1 p2 : Phase, IntegrableOn
      (fun u => (1-u/avgTau δ N)*centredScore f sh.kernel (t+u) (φ (t+u) t p1) (φ (t+u) t p2))
      (Icc (lagStart δ N late) (lagEnd δ N late)) volume)
    (hI0 : ∀ u ∈ Icc (lagStart δ N late) (lagEnd δ N late),
      0 ≤ 1 - u/avgTau δ N ∧ 1 - u/avgTau δ N ≤ 1)
    (cc : ℝ → ℝ) (hcc : IntegrableOn cc (Icc (lagStart δ N late) (lagEnd δ N late)) volume)
    (hcost : charge N * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), cc u ≤
      shellTaylorCost δ N late sh ball φ t z z' ((‖e‖+‖e'‖)/shellEll δ N late sh.r))
    (hpt : ∀ u ∈ Icc (lagStart δ N late) (lagEnd δ N late),
      ‖relRefPos φ t u z z'‖ ≠ coreRadius δ N →
      |centredScore f sh.kernel (t+u) (φ (t+u) t (z+stepUnscale N e)) (φ (t+u) t (z'+stepUnscale N e'))
        - centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z')
        - lagLin f sh.kernel N φ t u z z' e - lagLin f sh.kernel N φ t u z' z e'| ≤ B5 * cc u) :
    |shellPrimitive δ N late sh f φ t (z+stepUnscale N e) (z'+stepUnscale N e') -
        shellPrimitive δ N late sh f φ t z z' - shellGradient δ N late sh f φ t z z' e -
        shellGradient δ N late sh f φ t z' z e'| ≤
      B5 * shellTaylorCost δ N late sh ball φ t z z' ((‖e‖+‖e'‖)/shellEll δ N late sh.r) := by
  obtain ⟨hL1, hid1⟩ := hV z z' hgood e
  obtain ⟨hL2, hid2⟩ := hV z' z hgood' e'
  have key := shell_lag_integral_bound (I := Icc (lagStart δ N late) (lagEnd δ N late))
    (X := fun u => (1-u/avgTau δ N)*centredScore f sh.kernel (t+u)
      (φ (t+u) t (z+stepUnscale N e)) (φ (t+u) t (z'+stepUnscale N e')))
    (Y := fun u => (1-u/avgTau δ N)*centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z'))
    (Z := fun u => (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u z z' e)
    (W := fun u => (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u z' z e')
    (cc := cc) (hint _ _) (hint _ _) hL1 hL2 hcc hB5 (by
      filter_upwards [hgood, ae_restrict_mem measurableSet_Icc] with u hu hmem
      have hD := hpt u hmem hu
      have hf := hI0 u hmem
      have e1 : (1-u/avgTau δ N)*centredScore f sh.kernel (t+u)
            (φ (t+u) t (z+stepUnscale N e)) (φ (t+u) t (z'+stepUnscale N e'))
          - (1-u/avgTau δ N)*centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z')
          - (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u z z' e
          - (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u z' z e' =
        (1-u/avgTau δ N) * (centredScore f sh.kernel (t+u)
            (φ (t+u) t (z+stepUnscale N e)) (φ (t+u) t (z'+stepUnscale N e'))
          - centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z')
          - lagLin f sh.kernel N φ t u z z' e - lagLin f sh.kernel N φ t u z' z e') := by ring
      show |(1-u/avgTau δ N)*centredScore f sh.kernel (t+u)
            (φ (t+u) t (z+stepUnscale N e)) (φ (t+u) t (z'+stepUnscale N e'))
          - (1-u/avgTau δ N)*centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z')
          - (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u z z' e
          - (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u z' z e'| ≤ B5 * cc u
      rw [e1, abs_mul, abs_of_nonneg hf.1]
      calc (1-u/avgTau δ N) * |centredScore f sh.kernel (t+u)
              (φ (t+u) t (z+stepUnscale N e)) (φ (t+u) t (z'+stepUnscale N e'))
            - centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z')
            - lagLin f sh.kernel N φ t u z z' e - lagLin f sh.kernel N φ t u z' z e'|
          ≤ |centredScore f sh.kernel (t+u)
              (φ (t+u) t (z+stepUnscale N e)) (φ (t+u) t (z'+stepUnscale N e'))
            - centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z')
            - lagLin f sh.kernel N φ t u z z' e - lagLin f sh.kernel N φ t u z' z e'| :=
            mul_le_of_le_one_left (abs_nonneg _) hf.2
        _ ≤ B5 * cc u := hD)
  have hprod : charge N * (∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        (1-u/avgTau δ N)*centredScore f sh.kernel (t+u)
          (φ (t+u) t (z+stepUnscale N e)) (φ (t+u) t (z'+stepUnscale N e'))) -
      charge N * (∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        (1-u/avgTau δ N)*centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z')) -
      charge N * (∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u z z' e) -
      charge N * (∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u z' z e') =
      charge N * ((∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        (1-u/avgTau δ N)*centredScore f sh.kernel (t+u)
          (φ (t+u) t (z+stepUnscale N e)) (φ (t+u) t (z'+stepUnscale N e'))) -
        (∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        (1-u/avgTau δ N)*centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z')) -
        (∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u z z' e) -
        (∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u z' z e')) := by ring
  unfold shellPrimitive
  rw [hid1, hid2, hprod, abs_mul, abs_of_pos hcharge]
  calc charge N * |(∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
          (1-u/avgTau δ N)*centredScore f sh.kernel (t+u)
            (φ (t+u) t (z+stepUnscale N e)) (φ (t+u) t (z'+stepUnscale N e'))) -
        (∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
          (1-u/avgTau δ N)*centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z')) -
        (∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
          (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u z z' e) -
        (∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
          (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u z' z e')|
      ≤ charge N * (B5 * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), cc u) :=
        mul_le_mul_of_nonneg_left key hcharge.le
    _ = B5 * (charge N * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), cc u) := by ring
    _ ≤ B5 * shellTaylorCost δ N late sh ball φ t z z' ((‖e‖+‖e'‖)/shellEll δ N late sh.r) :=
        mul_le_mul_of_nonneg_left hcost hB5

/-- Pairs of marks whose clamped reference distance meets the core radius on the lag interval. -/
def shellBadPairs (φ : ℝ → ℝ → Phase → Phase) (t lo L c : ℝ) : Set (Phase × Phase) :=
  {zz | (volume.restrict (Icc lo L))
    (Prod.mk zz ⁻¹' {p : (Phase × Phase) × ℝ | ‖relRefPos φ t (tpClamp L p.2) p.1.1 p.1.2‖ = c}) ≠ 0}

/-- The exceptional set of clamped distances is closed, hence measurable. -/
lemma shell_bad_set_measurable {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    {t L : ℝ} (c : ℝ) (hflow : ReferenceFlow T pad f φ) (ht : t ∈ paddedWindow T pad)
    (hW : ∀ v ∈ Icc 0 L, t + v ∈ paddedWindow T pad) (hL : 0 ≤ L) :
    MeasurableSet {p : (Phase × Phase) × ℝ | ‖relRefPos φ t (tpClamp L p.2) p.1.1 p.1.2‖ = c} := by
  have hA : Continuous (fun p : (Phase × Phase) × ℝ => φ (t + tpClamp L p.2) t p.1.1) :=
    flowClamp_cont hflow ht hW hL continuous_snd (continuous_fst.comp continuous_fst)
  have hB : Continuous (fun p : (Phase × Phase) × ℝ => φ (t + tpClamp L p.2) t p.1.2) :=
    flowClamp_cont hflow ht hW hL continuous_snd (continuous_snd.comp continuous_fst)
  have hg : Continuous (fun p : (Phase × Phase) × ℝ =>
      ‖relRefPos φ t (tpClamp L p.2) p.1.1 p.1.2‖) := by
    unfold relRefPos
    exact ((hA.fst).sub (hB.fst)).norm
  exact (isClosed_eq hg continuous_const).measurableSet

/-- The set of pairs with a non-null exceptional section is measurable. -/
lemma shell_bad_pairs_measurable {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    {t lo L c : ℝ} (hflow : ReferenceFlow T pad f φ) (ht : t ∈ paddedWindow T pad)
    (hW : ∀ v ∈ Icc 0 L, t + v ∈ paddedWindow T pad) (hL : 0 ≤ L) :
    MeasurableSet (shellBadPairs φ t lo L c) := by
  have hm : Measurable fun zz : Phase × Phase => (volume.restrict (Icc lo L))
      (Prod.mk zz ⁻¹' {p : (Phase × Phase) × ℝ | ‖relRefPos φ t (tpClamp L p.2) p.1.1 p.1.2‖ = c}) :=
    measurable_measure_prodMk_left (shell_bad_set_measurable c hflow ht hW hL)
  exact hm (measurableSet_singleton (0 : ENNReal)).compl

/-- A good (a.e. off the core) pair gives a null exceptional section, with clamp equal to identity. -/
lemma shell_null_of_good {φ : ℝ → ℝ → Phase → Phase} {t lo L c : ℝ} {a b : Phase}
    (hlo : 0 ≤ lo) (hlL : lo ≤ L)
    (hgood : ∀ᵐ u ∂(volume.restrict (Icc lo L)), ‖relRefPos φ t u a b‖ ≠ c) :
    (volume.restrict (Icc lo L)) {u | ‖relRefPos φ t (tpClamp L u) a b‖ = c} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hgood, ae_restrict_mem measurableSet_Icc] with u hu hmem
  intro hmemS
  apply hu
  have h2 : ‖relRefPos φ t (tpClamp L u) a b‖ = c := hmemS
  rwa [tpClamp_of_mem ⟨hlo.trans hmem.1, hmem.2⟩] at h2

/-- A null exceptional section gives a.e. off-core distances. -/
lemma shell_ae_of_null {φ : ℝ → ℝ → Phase → Phase} {t lo L c : ℝ} {a b : Phase}
    (hlo : 0 ≤ lo)
    (hnull : (volume.restrict (Icc lo L)) {u | ‖relRefPos φ t (tpClamp L u) a b‖ = c} = 0) :
    ∀ᵐ u ∂(volume.restrict (Icc lo L)), ‖relRefPos φ t u a b‖ ≠ c := by
  rw [measure_eq_zero_iff_ae_notMem] at hnull
  filter_upwards [hnull, ae_restrict_mem measurableSet_Icc] with u hu hmem
  intro heq
  apply hu
  show ‖relRefPos φ t (tpClamp L u) a b‖ = c
  rwa [tpClamp_of_mem ⟨hlo.trans hmem.1, hmem.2⟩]

/-- The centred-score integrand with both marks moved by the flow is integrable on the lag window. -/
lemma shell_centred_integrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ} {K : Pos → Pos} {M : ℝ}
    {φ : ℝ → ℝ → Phase → Phase} {t τ L lo : ℝ}
    (hf : RepulsiveData T pad C c f) (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∀ x, ‖K x‖ ≤ M) (hflow : ReferenceFlow T pad f φ) (ht : t ∈ paddedWindow T pad)
    (hcov : Icc t (t + L) ⊆ paddedWindow T pad) (hL : 0 ≤ L) (hlo : 0 ≤ lo) (hloL : lo ≤ L)
    (p1 p2 : Phase) :
    IntegrableOn (fun u => (1-u/τ)*centredScore f K (t+u) (φ (t+u) t p1) (φ (t+u) t p2))
      (Icc lo L) volume := by
  have hc := gg2_clamp_cont (τ := τ) hf hKc hKodd hKb ((norm_nonneg _).trans (hKb 0)) hflow ht hcov hL
  have hpair : Continuous (fun u : ℝ => ((p1, p2), u)) := continuous_const.prodMk continuous_id
  have hc2 : Continuous (fun u : ℝ => gg2Integrand f K φ t τ L p1 p2 u) := hc.comp hpair
  have hcI : IntegrableOn (fun u : ℝ => gg2Integrand f K φ t τ L p1 p2 u) (Icc lo L) volume :=
    (hc2.continuousOn.integrableOn_Icc).mono_set (Icc_subset_Icc hlo le_rfl)
  refine hcI.congr_fun (fun u hu => ?_) measurableSet_Icc
  have hu0 : u ∈ Icc 0 L := ⟨hlo.trans hu.1, hu.2⟩
  simp only [gg2Integrand, tpClamp_of_mem hu0]

/-- ST11: the second-order remainder of the shell primitive, almost everywhere on the product of
the mark law.  Pointwise bounds come from TS5 with the TS7 integrand, the exceptional pairs are
null by Fubini and the first conjunct of TS6, and the swap of the two marks keeps this null. -/
theorem shell_taylor_remainder_ae (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ B small : ℝ, 0 < B ∧ 0 < small ∧ small ≤ 1 ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ᵐ zz : Phase × Phase ∂((markLaw f t).prod (markLaw f t)),
        ∀ e e' : Phase, (‖e‖+‖e'‖)/shellEll δ N late sh.r ≤ small →
          |shellPrimitive δ N late sh f φ t (zz.1+stepUnscale N e) (zz.2+stepUnscale N e') -
              shellPrimitive δ N late sh f φ t zz.1 zz.2 -
              shellGradient δ N late sh f φ t zz.1 zz.2 e -
              shellGradient δ N late sh f φ t zz.2 zz.1 e'| ≤
            B*shellTaylorCost δ N late sh ball φ t zz.1 zz.2 ((‖e‖+‖e'‖)/shellEll δ N late sh.r) := by
  obtain ⟨B, small, hB, hsm, hsm1, N₁, hrem⟩ :=
    lag_remainder δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball hball
  obtain ⟨N₂, hcost⟩ := lag_cost_integral δ σ T pad Cdata cdata Csh hδ hδ' ball hball
  obtain ⟨N₃, hgoodG⟩ :=
    shellGradient_eq_integral_good δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨N₄, hgrad⟩ := shellGradient_eq_integral δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨B, small, hB, hsm, hsm1, 0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨N₅, hN₅⟩ := outer_avgTau_eventually δ hδ' (pad / 2) (by linarith)
  refine ⟨B, small, hB, hsm, hsm1, max (max N₁ N₂) (max (max N₃ N₄) N₅), ?_⟩
  intro N f φ t late sh hN hS
  have hNa : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hN
  have hNb : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hN
  have hNc : N₃ ≤ N :=
    le_trans (le_trans (le_trans (le_max_left N₃ N₄) (le_max_left _ N₅)) (le_max_right _ _)) hN
  have hNd : N₄ ≤ N :=
    le_trans (le_trans (le_trans (le_max_right N₃ N₄) (le_max_left _ N₅)) (le_max_right _ _)) hN
  have hNe : N₅ ≤ N := le_trans (le_trans (le_max_right _ N₅) (le_max_right _ _)) hN
  have hf := hS.data
  obtain ⟨hflow, htr⟩ := hS.flow
  obtain ⟨hr0, -, -, hKc, hKodd, -, hKb, -, -, -, -, -, -⟩ := hS.valid
  have hN1r : (1:ℝ) ≤ N := by exact_mod_cast (le_trans (by norm_num) hS.two_le)
  have hNpos : (0:ℝ) < N := by linarith
  have hτ : 0 < avgTau δ N := by unfold avgTau; exact Real.rpow_pos_of_pos hNpos _
  have hNav : avgTau δ N ≤ pad / 2 := hN₅ N hNe
  have hR : 0 < radiusR δ N := by unfold radiusR; exact Real.rpow_pos_of_pos hNpos _
  have hrad : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau; exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
  have hlagEnd0 : 0 ≤ lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have hlagStart0 : 0 ≤ lagStart δ N late := by unfold lagStart; split_ifs <;> linarith
  have hlagab : lagStart δ N late ≤ lagEnd δ N late := by
    unfold lagStart lagEnd; split_ifs <;> linarith
  have hlagEndτ : lagEnd δ N late ≤ avgTau δ N := by unfold lagEnd; split_ifs <;> linarith
  have hLhalf : lagEnd δ N late ≤ pad / 2 := le_trans hlagEndτ hNav
  have hshell0 : 0 ≤ shellEll δ N late sh.r := by
    unfold shellEll; exact div_nonneg hr0.le hlagEnd0
  have ht : t ∈ paddedWindow T pad := ⟨by linarith [hS.time.1], by linarith [hS.time.2]⟩
  have hcov : Icc t (t + lagEnd δ N late) ⊆ paddedWindow T pad := by
    intro x hx
    exact ⟨by linarith [hS.time.1, hx.1], by linarith [hS.time.2, hx.2, hLhalf]⟩
  have hW : ∀ v ∈ Icc 0 (lagEnd δ N late), t + v ∈ paddedWindow T pad :=
    fun v hv => hcov ⟨by linarith [hv.1], by linarith [hv.2]⟩
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hcharge : 0 < charge N := by unfold charge; exact inv_pos.mpr hNpos
  have hI0 : ∀ u ∈ Icc (lagStart δ N late) (lagEnd δ N late),
      0 ≤ 1 - u/avgTau δ N ∧ 1 - u/avgTau δ N ≤ 1 := by
    intro u hu
    have hu0 : 0 ≤ u := hlagStart0.trans hu.1
    have hdiv0 : 0 ≤ u / avgTau δ N := div_nonneg hu0 hτ.le
    have hdiv1 : u / avgTau δ N ≤ 1 := by
      rw [div_le_iff₀ hτ]; linarith [hu.2, hlagEndτ]
    constructor <;> linarith
  have hint : ∀ p1 p2 : Phase, IntegrableOn
      (fun u => (1-u/avgTau δ N)*centredScore f sh.kernel (t+u) (φ (t+u) t p1) (φ (t+u) t p2))
      (Icc (lagStart δ N late) (lagEnd δ N late)) volume :=
    fun p1 p2 => shell_centred_integrable hf hKc hKodd hKb hflow ht hcov hlagEnd0 hlagStart0
      hlagab p1 p2
  have hV : ∀ a b : Phase, (∀ᵐ u ∂(volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late))),
      ‖relRefPos φ t u a b‖ ≠ coreRadius δ N) → ∀ g : Phase,
      IntegrableOn (fun u => (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u a b g)
        (Icc (lagStart δ N late) (lagEnd δ N late)) volume ∧
      shellGradient δ N late sh f φ t a b g =
        charge N*∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
          (1-u/avgTau δ N)*lagLin f sh.kernel N φ t u a b g :=
    fun a b hab g => hgoodG N f φ t late sh hNc hS a b hab g
  -- Fubini: the exceptional pairs are null for the product measure
  have hBmeas := shell_bad_pairs_measurable (t := t) (lo := lagStart δ N late)
    (L := lagEnd δ N late) (c := coreRadius δ N) hflow ht hW hlagEnd0
  have hae0 : ∀ᵐ zz ∂((markLaw f t).prod (markLaw f t)),
      zz ∉ shellBadPairs φ t (lagStart δ N late) (lagEnd δ N late) (coreRadius δ N) := by
    have hnull : ((markLaw f t).prod (markLaw f t))
        (shellBadPairs φ t (lagStart δ N late) (lagEnd δ N late) (coreRadius δ N)) = 0 := by
      rw [Measure.prod_apply hBmeas]
      have hae : ∀ᵐ z ∂(markLaw f t),
          (markLaw f t) (Prod.mk z ⁻¹' shellBadPairs φ t (lagStart δ N late) (lagEnd δ N late)
            (coreRadius δ N)) = 0 := by
        refine Filter.Eventually.of_forall fun z => ?_
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [(hgrad N f φ t late sh hNd hS z)] with z' hz'
        intro hmem
        exact hmem (shell_null_of_good hlagStart0 hlagab hz'.1)
      exact (lintegral_congr_ae hae).trans lintegral_zero
    exact measure_eq_zero_iff_ae_notMem.mp hnull
  have hswapQ : QuasiMeasurePreserving Prod.swap ((markLaw f t).prod (markLaw f t))
      ((markLaw f t).prod (markLaw f t)) :=
    ⟨measurable_swap.aemeasurable, by rw [Measure.prod_swap]; try exact Measure.AbsolutelyContinuous.rfl⟩
  have hae1 := QuasiMeasurePreserving.ae hswapQ hae0
  filter_upwards [hae0, hae1] with zz h0 h1
  intro e e' hsmall
  have hgA : ∀ᵐ u ∂(volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late))),
      ‖relRefPos φ t u zz.1 zz.2‖ ≠ coreRadius δ N :=
    shell_ae_of_null hlagStart0 (by
      have hc' : (volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late)))
          (Prod.mk zz ⁻¹' {p : (Phase × Phase) × ℝ |
            ‖relRefPos φ t (tpClamp (lagEnd δ N late) p.2) p.1.1 p.1.2‖ = coreRadius δ N}) = 0 := by
        by_contra hc
        exact h0 hc
      exact hc')
  have hgB : ∀ᵐ u ∂(volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late))),
      ‖relRefPos φ t u zz.2 zz.1‖ ≠ coreRadius δ N :=
    shell_ae_of_null hlagStart0 (by
      have hc' : (volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late)))
          (Prod.mk (Prod.swap zz) ⁻¹' {p : (Phase × Phase) × ℝ |
            ‖relRefPos φ t (tpClamp (lagEnd δ N late) p.2) p.1.1 p.1.2‖ = coreRadius δ N}) = 0 := by
        by_contra hc
        exact h1 hc
      exact hc')
  have hw0 : 0 ≤ (‖e‖+‖e'‖)/shellEll δ N late sh.r :=
    div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hshell0
  have hw1 : (‖e‖+‖e'‖)/shellEll δ N late sh.r ≤ 1 := hsmall.trans hsm1
  have hcI := hcost N f φ t late sh hNb hS zz.1 zz.2 ((‖e‖+‖e'‖)/shellEll δ N late sh.r) ⟨hw0, hw1⟩
  refine shell_pair_taylor_bound (B5 := B) hB.le hcharge zz.1 zz.2 e e' hgA hgB hV hint hI0 _
    hcI.1 hcI.2 ?_
  intro u hu hne
  refine le_trans (hrem N f φ t late sh hNa hS u ⟨hlagStart0.trans hu.1, hu.2⟩ zz.1 zz.2 e e'
    hsmall hne) (le_of_eq ?_)
  ring

end RepulsiveChaos
