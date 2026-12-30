module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section2.Proofs.ImpNearComb
public import ChaosF.Section2.Proofs.ImpWeight

/-! # Part F, Section 2: the near field, probability and sums (file ImpNearMain)

Helper prefix `in_`.  For each dyadic scale `y_j` we apply `RepulsiveChaos.omit_rows` to the weight `in_U`; the union over the
scales gives one event and one removed set `R`, and for every row `i ∉ R` the near sum of `∫_I q |K^near|` is bounded by
`4 C L^K h (r + 22 q/d²)`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open scoped ENNReal

/-- The conclusion of `RepulsiveChaos.omit_rows` (with `k = 0`) for the weights, as a proposition. -/
def in_OmitProp (θ A B C : ℝ) (K N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (U : Phase → Phase → ℝ),
    Measurable (Function.uncurry U) → (∀ z z', 0 ≤ U z z' ∧ U z z' ≤ 1) →
    (∀ z, (N : ℝ) * (∫ z', U z z' ∂μ) ≤ B * RepulsiveChaos.logScale N ^ (0 : ℕ)) →
    ∃ removed : (Fin N → Phase) → Finset (Fin N),
      (∀ i : Fin N, MeasurableSet {Z | i ∈ removed Z}) ∧
      ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
        (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-A * (N : ℝ) ^ θ)) ∧
        ∀ Z ∈ G, ((removed Z).card : ℝ) ≤ C * (N : ℝ) ^ θ * RepulsiveChaos.logScale N ^ K ∧
          ∀ i, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ removed Z), U (Z i) (Z j)) ≤
            C * RepulsiveChaos.logScale N ^ K

lemma in_psi_swap (y : ℝ) (x x' : Pos) : in_psi y (x - x') = in_psi y (x' - x) := by
  unfold in_psi
  rw [norm_sub_rev]

lemma in_g_swap (φ : ℝ → ℝ → Phase → Phase) (a c e y : ℝ) (z z' : Phase) (u : ℝ) :
    in_g φ a c e y z z' u = in_g φ a c e y z' z u := by
  unfold in_g
  exact in_psi_swap _ _ _

/-- The weight is symmetric in its two arguments. -/
lemma in_U_symm (φ : ℝ → ℝ → Phase → Phase) (a c e h y q : ℝ) (z z' : Phase) :
    in_U φ a c e h y q z z' = in_U φ a c e h y q z' z := by
  unfold in_U
  simp_rw [in_g_swap φ a c e y z z']

/-- The time integrand of `in_U` is integrable in the time variable. -/
lemma in_int_u {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    {y q : ℝ} (hq : 0 ≤ q) (hy : 0 < y) (z z' : Phase) :
    Integrable (fun u : ℝ => q * (y ^ 2)⁻¹ * in_g φ a c e y z z' u) (volume.restrict (uIoc c e)) := by
  haveI : IsFiniteMeasure (volume.restrict (uIoc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_uIoc_lt_top⟩
  have hG : Continuous (fun u : ℝ => (((z, z') : Phase × Phase), u)) :=
    (continuous_const.prodMk continuous_const).prodMk continuous_id
  have hcg : Continuous (fun u : ℝ => in_g φ a c e y z z' u) := by
    have h0 := (in_g_cont hφ ha hc he y).comp hG
    exact h0
  refine Integrable.mono' (integrable_const (q * (y ^ 2)⁻¹)) (continuous_const.mul hcg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (in_g_bounds φ a c e y z z' u hy hq).1]
  exact (in_g_bounds φ a c e y z z' u hy hq).2

/-- Sum of the dyadic denominators: `Σ_{j ≤ J} h (y_j + q y_j⁻²) ≤ h (r + 22 q/d²)`. -/
lemma in_sum_den {d r h q : ℝ} (hd : 0 < d) (hq : 0 ≤ q) (hh : 0 < h) (J : ℕ) (hJ2 : (2 : ℝ) ^ J * d ≤ 2 * r) :
    ∑ j ∈ Finset.range (J + 1), h * (in_y d j + q * (in_y d j ^ 2)⁻¹) ≤ h * (r + 22 * q / d ^ 2) := by
  have hA : ∑ j ∈ Finset.range (J + 1), in_y d j ≤ r := by
    have h1 := in_sum_y d hd.le J
    have h2 : (2 : ℝ) ^ J * d / 2 ≤ r := by linarith
    unfold in_y
    linarith
  have hB : ∑ j ∈ Finset.range (J + 1), q * (in_y d j ^ 2)⁻¹ ≤ q * (22 / d ^ 2) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hq
    have := in_sum_inv_sq d hd J
    unfold in_y
    exact this
  have hsplit : ∑ j ∈ Finset.range (J + 1), h * (in_y d j + q * (in_y d j ^ 2)⁻¹) =
      h * (∑ j ∈ Finset.range (J + 1), in_y d j) + h * (∑ j ∈ Finset.range (J + 1), q * (in_y d j ^ 2)⁻¹) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit]
  have h3 := mul_le_mul_of_nonneg_left hA hh.le
  have h4 := mul_le_mul_of_nonneg_left hB hh.le
  have h5 : h * (q * (22 / d ^ 2)) = h * (22 * q / d ^ 2) := by ring
  rw [h5] at h4
  nlinarith [h3, h4]

/-- **Near field.** For one interval `(c, e)` of length at most `h`, the exceptional events of `omit_rows` over the
dyadic scales `y_j = in_y d j` (`j ≤ J`), and the removed set `R`, give for every row `i ∉ R` the bound
`Σ_{k≠i} ∫_{(c,e]} q |K^near(X_u Z_i - X_u Z_k)| du ≤ 4 C L^K h (r + 22 q/d²)`. -/
theorem in_near {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ} (hCf : 0 < Cf)
    {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {θ A C : ℝ} {K N₀ : ℕ} (hC : 0 < C)
    (hom : in_OmitProp θ A (64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol + 1) C K N₀)
    {N : ℕ} (hN₀ : N₀ ≤ N) (hN : 2 ≤ N) {ε d r h q : ℝ} (hε : 0 < ε) (hd : 0 < d) (hdr : d ≤ r)
    (hεd : ε ≤ d / 16) (hεr : ε ≤ r / 16) (hh : 0 < h) (hq : 0 ≤ q) (hNq : (N : ℝ) * q = 1)
    {a c e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    (hlen : |e - c| ≤ h) (J : ℕ) (hJ1 : r / 4 ≤ in_y d J) (hJ2 : (2 : ℝ) ^ J * d ≤ 2 * r) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => RepulsiveChaos.markLaw f a) Gᶜ ≤
        ENNReal.ofReal (((J : ℝ) + 1) * Real.exp (-A * (N : ℝ) ^ θ)) ∧
      ∀ Z ∈ G, ∃ R : Finset (Fin N), (R.card : ℝ) ≤
          2 * ((J : ℝ) + 1) * C * (N : ℝ) ^ θ * RepulsiveChaos.logScale N ^ K ∧
        ∀ i ∉ R, ∑ k ∈ Finset.univ.filter (fun k => k ≠ i),
          ∫ u in uIoc c e, q * ‖outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1) -
            outForce χ ζ ε r ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖
          ≤ 4 * (C * RepulsiveChaos.logScale N ^ K) * (h * (r + 22 * q / d ^ 2)) := by
  have hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (dns_markLaw_facts hf.toDensData a ha).1
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : (0 : ℝ) < RepulsiveChaos.logScale N := by
    unfold RepulsiveChaos.logScale
    apply Real.log_pos
    linarith
  have hT₀ : 0 < C * RepulsiveChaos.logScale N ^ K := mul_pos hC (pow_pos hL K)
  have hρ : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hCf.le
  have hbv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have hmean : ∀ j : ℕ, ∀ z : Phase,
      (N : ℝ) * (∫ z', in_U φ a c e h (in_y d j) q z z' ∂(RepulsiveChaos.markLaw f a)) ≤
        (64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol + 1) * RepulsiveChaos.logScale N ^ (0 : ℕ) := by
    intro j z
    have h1 := in_U_mean hf hφ ha hc he hh (in_y_pos hd j) hq hlen z
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h2 := mul_le_mul_of_nonneg_left h1 hN0
    have h3 : (N : ℝ) * (64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q) =
        64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol := by
      linear_combination (64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol) * hNq
    rw [pow_zero, mul_one]
    linarith
  have hj : ∀ j : ℕ, ∃ removed : (Fin N → Phase) → Finset (Fin N),
      (∀ i : Fin N, MeasurableSet {Z | i ∈ removed Z}) ∧
      ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
        (Measure.pi fun _ : Fin N => RepulsiveChaos.markLaw f a) Gᶜ ≤
          ENNReal.ofReal (Real.exp (-A * (N : ℝ) ^ θ)) ∧
        ∀ Z ∈ G, ((removed Z).card : ℝ) ≤ C * (N : ℝ) ^ θ * RepulsiveChaos.logScale N ^ K ∧
          ∀ i, (∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ∉ removed Z),
            in_U φ a c e h (in_y d j) q (Z i) (Z k)) ≤ C * RepulsiveChaos.logScale N ^ K := by
    intro j
    exact hom N hN₀ hN (RepulsiveChaos.markLaw f a) (in_U φ a c e h (in_y d j) q)
      (in_U_meas hφ ha hc he h q (in_y d j))
      (fun z z' => in_U_bounds φ a c e h (in_y d j) q hh (in_y_pos hd j) hq hlen z z') (hmean j)
  choose removed hremm Gf hGfm hGfmass hGfgood using hj
  refine ⟨⋂ j ∈ Finset.range (J + 1), Gf j, Finset.measurableSet_biInter _ (fun j _ => hGfm j), ?_, ?_⟩
  · rw [show (⋂ j ∈ Finset.range (J + 1), Gf j)ᶜ = ⋃ j ∈ Finset.range (J + 1), (Gf j)ᶜ by
      ext Z
      simp]
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hGfmass j).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (Real.exp_pos _).le)]
    congr 1
    simp [Finset.sum_const, Finset.card_range]
  · intro Z hZ
    have hZj : ∀ j ∈ Finset.range (J + 1), Z ∈ Gf j := fun j hj' => Set.mem_iInter₂.1 hZ j hj'
    refine ⟨(Finset.range (J + 1)).biUnion
      (fun j => removed j Z ∪ Finset.univ.filter (fun i => i ∉ removed j Z ∧
        C * RepulsiveChaos.logScale N ^ K < ∑ k ∈ removed j Z, in_U φ a c e h (in_y d j) q (Z i) (Z k))), ?_, ?_⟩
    · have hbound_j : ∀ j ∈ Finset.range (J + 1),
          (((removed j Z ∪ Finset.univ.filter (fun i => i ∉ removed j Z ∧
            C * RepulsiveChaos.logScale N ^ K < ∑ k ∈ removed j Z, in_U φ a c e h (in_y d j) q (Z i) (Z k))).card : ℕ) : ℝ) ≤
            2 * (C * (N : ℝ) ^ θ * RepulsiveChaos.logScale N ^ K) := by
        intro j hj'
        have hcomb := in_comb (fun i k => in_U φ a c e h (in_y d j) q (Z i) (Z k))
          (fun i k => in_U_symm φ a c e h (in_y d j) q (Z i) (Z k))
          (fun i k => (in_U_bounds φ a c e h (in_y d j) q hh (in_y_pos hd j) hq hlen (Z i) (Z k)).1)
          (removed j Z) hT₀ (fun i => (hGfgood j Z (hZj j hj')).2 i)
        have hu : ((removed j Z ∪ Finset.univ.filter (fun i => i ∉ removed j Z ∧
            C * RepulsiveChaos.logScale N ^ K < ∑ k ∈ removed j Z, in_U φ a c e h (in_y d j) q (Z i) (Z k))).card : ℝ) ≤
            (removed j Z).card + (Finset.univ.filter (fun i => i ∉ removed j Z ∧
            C * RepulsiveChaos.logScale N ^ K < ∑ k ∈ removed j Z, in_U φ a c e h (in_y d j) q (Z i) (Z k))).card := by
          exact_mod_cast Finset.card_union_le _ _
        have hg := (hGfgood j Z (hZj j hj')).1
        linarith
      calc (((Finset.range (J + 1)).biUnion (fun j => removed j Z ∪ Finset.univ.filter (fun i => i ∉ removed j Z ∧
            C * RepulsiveChaos.logScale N ^ K < ∑ k ∈ removed j Z, in_U φ a c e h (in_y d j) q (Z i) (Z k))
            )).card : ℝ)
          ≤ ∑ j ∈ Finset.range (J + 1), (((removed j Z ∪ Finset.univ.filter (fun i => i ∉ removed j Z ∧
            C * RepulsiveChaos.logScale N ^ K < ∑ k ∈ removed j Z, in_U φ a c e h (in_y d j) q (Z i) (Z k))).card : ℕ) : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range (J + 1), 2 * (C * (N : ℝ) ^ θ * RepulsiveChaos.logScale N ^ K) :=
            Finset.sum_le_sum hbound_j
        _ = 2 * ((J : ℝ) + 1) * C * (N : ℝ) ^ θ * RepulsiveChaos.logScale N ^ K := by
            simp [Finset.sum_const, Finset.card_range]
            ring
    · intro i hi
      have hiR : ∀ j ∈ Finset.range (J + 1), i ∉ removed j Z ∧ ¬ (i ∉ removed j Z ∧
          C * RepulsiveChaos.logScale N ^ K < ∑ k ∈ removed j Z, in_U φ a c e h (in_y d j) q (Z i) (Z k)) := by
        intro j hj'
        constructor
        · intro hmem
          exact hi (Finset.mem_biUnion.2 ⟨j, hj', Finset.mem_union_left _ hmem⟩)
        · intro hmem
          exact hi (Finset.mem_biUnion.2 ⟨j, hj', Finset.mem_union_right _ (Finset.mem_filter.2
            ⟨Finset.mem_univ _, hmem⟩)⟩)
      have hrow : ∀ j ∈ Finset.range (J + 1),
          ∑ k ∈ Finset.univ.filter (fun k => k ≠ i), in_U φ a c e h (in_y d j) q (Z i) (Z k) ≤
            2 * (C * RepulsiveChaos.logScale N ^ K) := by
        intro j hj'
        have hR0 : ∑ k ∈ removed j Z, in_U φ a c e h (in_y d j) q (Z i) (Z k) ≤
            C * RepulsiveChaos.logScale N ^ K := by
          by_contra hcon
          exact (hiR j hj').2 ⟨(hiR j hj').1, not_le.1 hcon⟩
        have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun k => k ≠ i))
          (fun k => k ∈ removed j Z) (fun k => in_U φ a c e h (in_y d j) q (Z i) (Z k))
        rw [← hsplit]
        have hA : ∑ k ∈ (Finset.univ.filter (fun k => k ≠ i)).filter (fun k => k ∈ removed j Z),
            in_U φ a c e h (in_y d j) q (Z i) (Z k) ≤ C * RepulsiveChaos.logScale N ^ K := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ =>
            (in_U_bounds φ a c e h (in_y d j) q hh (in_y_pos hd j) hq hlen (Z i) (Z k)).1)) hR0
          intro k hk
          exact (Finset.mem_filter.1 hk).2
        have hB : ∑ k ∈ (Finset.univ.filter (fun k => k ≠ i)).filter (fun k => ¬ (k ∈ removed j Z)),
            in_U φ a c e h (in_y d j) q (Z i) (Z k) ≤ C * RepulsiveChaos.logScale N ^ K := by
          rw [Finset.filter_filter]
          exact (hGfgood j Z (hZj j hj')).2 i
        linarith
      have hdenpos : ∀ j : ℕ, 0 < h * (in_y d j + q * (in_y d j ^ 2)⁻¹) := fun j => by
        have := mul_nonneg hq (inv_nonneg.2 (sq_nonneg (in_y d j)))
        exact mul_pos hh (by linarith [in_y_pos hd j])
      have hNU : ∀ j k, ∫ u in uIoc c e, q * (in_y d j ^ 2)⁻¹ * in_g φ a c e (in_y d j) (Z i) (Z k) u =
          h * (in_y d j + q * (in_y d j ^ 2)⁻¹) * in_U φ a c e h (in_y d j) q (Z i) (Z k) := by
        intro j k
        have key : ∀ x y : ℝ, y ≠ 0 → y * (x / y) = x := fun x y hy => by field_simp
        unfold in_U
        exact (key _ _ (hdenpos j).ne').symm
      have hk : ∀ k : Fin N, ∫ u in uIoc c e, q * ‖outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1) -
            outForce χ ζ ε r ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖ ≤
          ∑ j ∈ Finset.range (J + 1), 2 * (∫ u in uIoc c e, q * (in_y d j ^ 2)⁻¹ *
            in_g φ a c e (in_y d j) (Z i) (Z k) u) := by
        intro k
        have hpt : ∀ u ∈ uIoc c e, q * ‖outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1) -
            outForce χ ζ ε r ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖ ≤
            ∑ j ∈ Finset.range (J + 1), 2 * (q * (in_y d j ^ 2)⁻¹ * in_g φ a c e (in_y d j) (Z i) (Z k) u) := by
          intro u hu
          have hclamp : in_clamp c e u = u := in_clamp_id (Set.uIoc_subset_uIcc hu)
          have hK := in_kern_le hχ hζ hε hd hdr hεd hεr J hJ1 ((φ u a (Z i)).1 - (φ u a (Z k)).1)
          have hg : ∀ j : ℕ, in_g φ a c e (in_y d j) (Z i) (Z k) u =
              in_psi (in_y d j) ((φ u a (Z i)).1 - (φ u a (Z k)).1) := by
            intro j
            unfold in_g
            rw [hclamp]
          calc q * ‖outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1) -
                outForce χ ζ ε r ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖
              ≤ q * (2 * ∑ j ∈ Finset.range (J + 1), (in_y d j ^ 2)⁻¹ *
                  in_psi (in_y d j) ((φ u a (Z i)).1 - (φ u a (Z k)).1)) :=
                mul_le_mul_of_nonneg_left hK hq
            _ = ∑ j ∈ Finset.range (J + 1), 2 * (q * (in_y d j ^ 2)⁻¹ *
                  in_g φ a c e (in_y d j) (Z i) (Z k) u) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro j _
                rw [hg j]
                ring
        calc ∫ u in uIoc c e, q * ‖outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1) -
              outForce χ ζ ε r ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖
            ≤ ∫ u in uIoc c e, ∑ j ∈ Finset.range (J + 1), 2 * (q * (in_y d j ^ 2)⁻¹ *
                in_g φ a c e (in_y d j) (Z i) (Z k) u) :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => mul_nonneg hq (norm_nonneg _))
                (integrable_finsetSum _ fun j _ =>
                  (in_int_u hf hφ ha hc he hq (in_y_pos hd j) (Z i) (Z k)).const_mul 2)
                ((ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun u hu => hpt u hu))
          _ = ∑ j ∈ Finset.range (J + 1), 2 * ∫ u in uIoc c e, q * (in_y d j ^ 2)⁻¹ *
                in_g φ a c e (in_y d j) (Z i) (Z k) u := by
              rw [integral_finsetSum _ (fun j _ => (in_int_u hf hφ ha hc he hq (in_y_pos hd j) (Z i) (Z k)).const_mul 2)]
              apply Finset.sum_congr rfl
              intro j _
              rw [integral_const_mul]
      calc ∑ k ∈ Finset.univ.filter (fun k => k ≠ i), ∫ u in uIoc c e,
            q * ‖outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1) -
              outForce χ ζ ε r ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖
          ≤ ∑ k ∈ Finset.univ.filter (fun k => k ≠ i), ∑ j ∈ Finset.range (J + 1), 2 *
              (∫ u in uIoc c e, q * (in_y d j ^ 2)⁻¹ * in_g φ a c e (in_y d j) (Z i) (Z k) u) :=
            Finset.sum_le_sum (fun k _ => hk k)
        _ = ∑ j ∈ Finset.range (J + 1), 2 * (h * (in_y d j + q * (in_y d j ^ 2)⁻¹) *
              ∑ k ∈ Finset.univ.filter (fun k => k ≠ i), in_U φ a c e h (in_y d j) q (Z i) (Z k)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [hNU j k]
        _ ≤ ∑ j ∈ Finset.range (J + 1), 2 * (h * (in_y d j + q * (in_y d j ^ 2)⁻¹) *
              (2 * (C * RepulsiveChaos.logScale N ^ K))) := by
            apply Finset.sum_le_sum
            intro j hj'
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left (hrow j hj') (hdenpos j).le
        _ = 4 * (C * RepulsiveChaos.logScale N ^ K) * ∑ j ∈ Finset.range (J + 1),
              h * (in_y d j + q * (in_y d j ^ 2)⁻¹) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ ≤ 4 * (C * RepulsiveChaos.logScale N ^ K) * (h * (r + 22 * q / d ^ 2)) :=
            mul_le_mul_of_nonneg_left (in_sum_den hd hq hh J hJ2) (by linarith)

end ChaosF.Proofs
