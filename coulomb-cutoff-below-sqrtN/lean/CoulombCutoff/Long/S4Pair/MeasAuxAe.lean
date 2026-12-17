module

public import CoulombCutoff.Long.S4Pair.MeasAux
public import CoulombCutoff.Long.S4Pair.MeasAuxLipRel
public import CoulombCutoff.Long.S4Pair.MeasAuxLipWeight
public import CoulombCutoff.Long.S4Pair.MeasAuxLipEnv
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Proposition 5 of rev3: differentiability along almost every trajectory (node B.2.1)

Auxiliary results for `extraDiff_ae_along_flow` (`AssemblyAuxFixed`; rev3 L1509-1517: "all
derivatives above can be taken almost everywhere ... the implicit change ... has a Lipschitz inverse
on the good image"; node B.2.1).

Route (the informal proof of `extraDiff_ae_along_flow`):
* `measAuxAe_ae_differentiableAt_of_locallyLipschitzOn`: Rademacher for a function locally
  Lipschitz on an open set (countable cover by open sets of Lipschitz continuity);
* `measAuxAe_ae_pair_of_ae`: a property holding a.e. on `ℝ × Phase × Phase` holds at
  `(t, z_i, z_k)` for a.e. `(t, Z)`, `i ≠ k` (the projection is a surjective linear map,
  `ae_comp_linearMap_mem_iff`);
* `PairEnv.measAuxAe_ae_extraDiff_of`: `ExtraDiff` holds a.e. on `(0, T) × Config N` if `P^m, P^τ`
  and `d` are locally Lipschitz in `(t, z, z')` and the weights in `(t, Z)`;
* `PairEnv.measAuxAe_extraDiff_along_flow_of`: where the cutoff of `eq:inverse` is one at `(t, Z)`,
  `(t, Z) = F(t, tl t Z)` with `F(t, Z̃) = (t, S_t Z̃)` (`orig`); if `F` maps null subsets of
  `(0, T) × Config N` to null sets, the bad set `{cutoff one, ¬ExtraDiff at (t, tl t Z)}` is null,
  and volume preservation with Fubini (`ae_ae_flow_of_ae_prod`) gives the statement along almost
  every trajectory.
Left to their own nodes (sorry): the local Lipschitz bounds `PairEnv.measAuxAe_primP_locLip`,
`PairEnv.measAuxAe_weight_locLip`, `PairEnv.measAuxAe_dik_locLip` (analytic, B.2.9 regularity of
the characteristics and of `ψ`); `PairEnv.measAuxAe_orig_locLip` follows from the bound on `d`
(`PairEnv.measAuxAe_orig_locLip_of`).
`measAuxAe_addHaar_image_null_of_locallyLipschitzOn` (locally Lipschitz images of null sets in
equal dimension are null) is proved via Hausdorff measure.

Differs from the paper: none (the paper asserts the a.e. statements without proof).

Main declarations: `PairEnv.measAuxAe_ae_extraDiff`, `PairEnv.measAuxAe_null_image_orig`,
`PairEnv.measAuxAe_extraDiff_along_flow_of`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-! ### Generic measure theory -/

/-- **Rademacher on an open set** for a locally Lipschitz function: `f` is differentiable at almost
every point of the open set `U` (cover `U` by countably many open sets on which `f` is Lipschitz,
`TopologicalSpace.isOpen_iUnion_countable`, and apply
`LipschitzOnWith.ae_differentiableWithinAt_of_mem` on each). -/
theorem measAuxAe_ae_differentiableAt_of_locallyLipschitzOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (μ : Measure E)
    [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {f : E → F} (hf : LocallyLipschitzOn U f) :
    ∀ᵐ x ∂μ, x ∈ U → DifferentiableAt ℝ f x := by
  have hV : ∀ x : U, ∃ V : Set E, IsOpen V ∧ (x : E) ∈ V ∧ ∃ K, LipschitzOnWith K f V := by
    intro x
    obtain ⟨K, t, ht, hK⟩ := hf x.2
    rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds x.2)] at ht
    obtain ⟨V, hVt, hVo, hxV⟩ := mem_nhds_iff.1 ht
    exact ⟨V, hVo, hxV, K, hK.mono hVt⟩
  choose V hVo hxV K hK using hV
  obtain ⟨S, hSc, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hcov : U ⊆ ⋃ x ∈ S, V x := by
    intro y hy
    rw [hSU]
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hxV _⟩
  have h1 : ∀ x ∈ S, ∀ᵐ y ∂μ, y ∈ V x → DifferentiableAt ℝ f y := fun x _ => by
    filter_upwards [(hK x).ae_differentiableWithinAt_of_mem (μ := μ)] with y hy hyV
    exact (hy hyV).differentiableAt ((hVo x).mem_nhds hyV)
  have h2 := (ae_ball_iff hSc).2 h1
  filter_upwards [h2] with y hy hyU
  obtain ⟨x, hxS, hyx⟩ := mem_iUnion₂.1 (hcov hyU)
  exact hy x hxS hyx

/-- **Locally Lipschitz images of null sets are null** in equal finite dimension: cover `U` by
countably many open sets `V_n` on which `f` is `K_n`-Lipschitz (as in
`measAuxAe_ae_differentiableAt_of_locallyLipschitzOn`); `μ` and `μH[d]`, `d = finrank`, are both
add-Haar (`isAddHaarMeasure_hausdorffMeasure`), hence mutually absolutely continuous, and
`μH[d] (f '' s) ≤ K^d μH[d] s` (`LipschitzOnWith.hausdorffMeasure_image_le`); sum over `n`. -/
theorem measAuxAe_addHaar_image_null_of_locallyLipschitzOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {f : E → E} (hf : LocallyLipschitzOn U f)
    {S : Set E} (hSU : S ⊆ U) (hS : μ S = 0) : μ (f '' S) = 0 := by
  have hV : ∀ x : U, ∃ V : Set E, IsOpen V ∧ (x : E) ∈ V ∧ ∃ K, LipschitzOnWith K f V := by
    intro x
    obtain ⟨K, t, ht, hK⟩ := hf x.2
    rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds x.2)] at ht
    obtain ⟨V, hVt, hVo, hxV⟩ := mem_nhds_iff.1 ht
    exact ⟨V, hVo, hxV, K, hK.mono hVt⟩
  choose V hVo hxV K hK using hV
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hcov : S ⊆ ⋃ x ∈ T, V x := by
    intro y hy
    rw [hTU]
    exact mem_iUnion.2 ⟨⟨y, hSU hy⟩, hxV _⟩
  have hνμ : μH[(Module.finrank ℝ E : ℝ)] ≪ μ := by
    have h := Measure.absolutelyContinuous_isAddHaarMeasure
      (μH[((Module.finrank ℝ E : ℕ) : ℝ)] : Measure E) μ
    exact h
  have hμν : μ ≪ μH[(Module.finrank ℝ E : ℝ)] := by
    have h := Measure.absolutelyContinuous_isAddHaarMeasure μ
      (μH[((Module.finrank ℝ E : ℕ) : ℝ)] : Measure E)
    exact h
  have hsub : f '' S ⊆ ⋃ x ∈ T, f '' (S ∩ V x) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨x, hxT, y, ⟨hy, hyx⟩, rfl⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff hTc).2 fun x _ => ?_)
  apply hμν
  have h1 := ((hK x).mono (inter_subset_right (s := S))).hausdorffMeasure_image_le
    (d := (Module.finrank ℝ E : ℝ)) (Nat.cast_nonneg _)
  have h2 : μH[(Module.finrank ℝ E : ℝ)] (S ∩ V x) = 0 :=
    hνμ (measure_mono_null inter_subset_left hS)
  rw [h2, mul_zero] at h1
  exact le_antisymm h1 zero_le

/-- Composition of locally Lipschitz maps on sets: `g ∘ f` is locally Lipschitz on `s` if `f` is
on `s`, `g` is on `t` and `f` maps `s` into `t` (`f` is continuous within `s`, so preimages of
neighbourhoods within `t` are neighbourhoods within `s`). -/
theorem measAuxAe_locallyLipschitzOn_comp {α β γ : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    [PseudoEMetricSpace γ] {s : Set α} {t : Set β} {g : β → γ} {f : α → β}
    (hg : LocallyLipschitzOn t g) (hf : LocallyLipschitzOn s f) (hmaps : MapsTo f s t) :
    LocallyLipschitzOn s (g ∘ f) := by
  intro x hx
  obtain ⟨Kg, t', ht', hKg⟩ := hg (hmaps hx)
  obtain ⟨Kf, u, hu, hKf⟩ := hf hx
  have hpre : f ⁻¹' t' ∈ 𝓝[s] x := (hf.continuousOn x hx).tendsto_nhdsWithin hmaps ht'
  exact ⟨Kg * Kf, u ∩ f ⁻¹' t', inter_mem hu hpre,
    hKg.comp (hKf.mono inter_subset_left) fun y hy => hy.2⟩

/-- Pairing of locally Lipschitz maps on a set (`LipschitzOnWith.prodMk` on the intersection of
the two neighbourhoods). -/
theorem measAuxAe_locallyLipschitzOn_prodMk {α β γ : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    [PseudoEMetricSpace γ] {s : Set α} {f : α → β} {g : α → γ}
    (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s fun x => (f x, g x) := by
  intro x hx
  obtain ⟨Kf, t, ht, hKf⟩ := hf hx
  obtain ⟨Kg, u, hu, hKg⟩ := hg hx
  exact ⟨max Kf Kg, t ∩ u, inter_mem ht hu,
    (hKf.mono inter_subset_left).prodMk (hKg.mono inter_subset_right)⟩

/-- A map into a finite product is locally Lipschitz on `s` if every coordinate is (intersect the
finitely many neighbourhoods; `edist_pi_le_iff`, constant the sum of the constants). -/
theorem measAuxAe_locallyLipschitzOn_pi {α ι : Type*} [PseudoEMetricSpace α] [Fintype ι] {β : ι → Type*}
    [∀ i, PseudoEMetricSpace (β i)] {s : Set α} {f : α → ∀ i, β i}
    (hf : ∀ i, LocallyLipschitzOn s fun x => f x i) : LocallyLipschitzOn s f := by
  intro x hx
  choose K t ht hK using fun i => hf i hx
  refine ⟨∑ i, K i, ⋂ i, t i, iInter_mem.2 ht, fun y hy z hz => ?_⟩
  rw [edist_pi_le_iff]
  intro i
  calc edist (f y i) (f z i) ≤ K i * edist y z := hK i (mem_iInter.1 hy i) (mem_iInter.1 hz i)
    _ ≤ ((∑ j, K j : NNReal) : ENNReal) * edist y z := by
      gcongr
      exact_mod_cast Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_univ i)

/-- A finite sum of maps locally Lipschitz on `s` is locally Lipschitz on `s`
(`LocallyLipschitzOn.add`, induction on the finset). -/
theorem measAuxAe_locallyLipschitzOn_sum {α ι β : Type*} [PseudoEMetricSpace α] [SeminormedAddCommGroup β] {s : Set α}
    (u : Finset ι) {f : ι → α → β} (hf : ∀ k ∈ u, LocallyLipschitzOn s (f k)) :
    LocallyLipschitzOn s fun x => ∑ k ∈ u, f k x := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (LocallyLipschitz.const (α := α) (0 : β)).locallyLipschitzOn
  | insert a u ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))


/-- Lebesgue measure on `ℝ × Phase × Phase` is an additive Haar measure. -/
theorem measAuxAe_isAddHaar_pair : (volume : Measure (ℝ × Phase × Phase)).IsAddHaarMeasure := by
  have := phase_isAddHaar
  have h2 : (volume : Measure (Phase × Phase)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- A property holding for a.e. `(t, z, z') ∈ ℝ × Phase × Phase` holds at `(t, z_i, z_k)` for
a.e. `(t, Z) ∈ ℝ × Config N`, `i ≠ k`: the map `(t, Z) ↦ (t, z_i, z_k)` is a surjective linear map
(`ae_comp_linearMap_mem_iff`). -/
theorem measAuxAe_ae_pair_of_ae {N : ℕ} {i k : Fin N} (hik : i ≠ k)
    {P : ℝ × Phase × Phase → Prop} (hP : ∀ᵐ p ∂(volume : Measure (ℝ × Phase × Phase)), P p) :
    ∀ᵐ q ∂(volume : Measure (ℝ × Config N)), P (q.1, q.2 i, q.2 k) := by
  have := timeConfig_isAddHaar N
  have := measAuxAe_isAddHaar_pair
  obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  let L : (ℝ × Config N) →ₗ[ℝ] (ℝ × Phase × Phase) :=
    (LinearMap.fst ℝ ℝ (Config N)).prod
      (((LinearMap.proj i : Config N →ₗ[ℝ] Phase).comp (LinearMap.snd ℝ ℝ (Config N))).prod
        ((LinearMap.proj k : Config N →ₗ[ℝ] Phase).comp (LinearMap.snd ℝ ℝ (Config N))))
  have hL : Function.Surjective L := by
    rintro ⟨s, a, b⟩
    refine ⟨(s, fun j => if j = i then a else if j = k then b else 0), ?_⟩
    simp [L, Ne.symm hik]
  have h1 : ∀ᵐ y ∂(volume : Measure (ℝ × Phase × Phase)), y ∈ tᶜ := by
    rw [ae_iff]
    simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using ht0
  have h2 := (ae_comp_linearMap_mem_iff L volume volume hL htm.compl).2 h1
  filter_upwards [h2] with q hq
  by_contra hnP
  exact hq (ht hnP)

/-! ### `ExtraDiff` almost everywhere -/

/-- **`ExtraDiff` holds a.e. on `(0, T) × Config N`** (B.2.1), given that `P^m, P^τ` and `d` are
locally Lipschitz in `(t, z, z')` and the weights in `(t, Z)` on `(0, T) × ·`: Rademacher
(`measAuxAe_ae_differentiableAt_of_locallyLipschitzOn`) on `ℝ × Phase × Phase` resp.
`ℝ × Config N`, the pull-back `measAuxAe_ae_pair_of_ae` for the pair functions, the chain rule. -/
theorem PairEnv.measAuxAe_ae_extraDiff_of (e : PairEnv) {N : ℕ} {T : ℝ}
    (hP : ∀ l, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      LocallyLipschitzOn (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase × Phase)))
        (fun q : ℝ × Phase × Phase => e.primP N l q.1 q.2.1 q.2.2))
    (hw : ∀ i : Fin N, LocallyLipschitzOn (Ioo (0 : ℝ) T ×ˢ (univ : Set (Config N)))
      (fun q : ℝ × Config N => e.weight N q.1 q.2 i))
    (hd : LocallyLipschitzOn (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase × Phase)))
      (fun q : ℝ × Phase × Phase => e.dik N q.1 q.2.1 q.2.2)) :
    ∀ᵐ q ∂(volume : Measure (ℝ × Config N)), q.1 ∈ Ioo (0 : ℝ) T → e.ExtraDiff N q.1 q.2 := by
  have := timeConfig_isAddHaar N
  have := measAuxAe_isAddHaar_pair
  have hU2 : IsOpen (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase × Phase))) := isOpen_Ioo.prod isOpen_univ
  have hUN : IsOpen (Ioo (0 : ℝ) T ×ˢ (univ : Set (Config N))) := isOpen_Ioo.prod isOpen_univ
  -- the pair functions
  have hpair : ∀ F : ℝ × Phase × Phase → ℝ,
      LocallyLipschitzOn (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase × Phase))) F →
      ∀ i k : Fin N, i ≠ k → ∀ᵐ q ∂(volume : Measure (ℝ × Config N)), q.1 ∈ Ioo (0 : ℝ) T →
        DifferentiableAt ℝ F (q.1, q.2 i, q.2 k) := by
    intro F hF i k hik
    have h1 := measAuxAe_ae_differentiableAt_of_locallyLipschitzOn volume hU2 hF
    filter_upwards [measAuxAe_ae_pair_of_ae hik h1] with q hq hq1
    exact hq ⟨hq1, mem_univ _⟩
  have hpairPos : ∀ F : ℝ × Phase × Phase → Pos,
      LocallyLipschitzOn (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase × Phase))) F →
      ∀ i k : Fin N, i ≠ k → ∀ᵐ q ∂(volume : Measure (ℝ × Config N)), q.1 ∈ Ioo (0 : ℝ) T →
        DifferentiableAt ℝ F (q.1, q.2 i, q.2 k) := by
    intro F hF i k hik
    have h1 := measAuxAe_ae_differentiableAt_of_locallyLipschitzOn volume hU2 hF
    filter_upwards [measAuxAe_ae_pair_of_ae hik h1] with q hq hq1
    exact hq ⟨hq1, mem_univ _⟩
  have hL : ∀ i k : Fin N, Differentiable ℝ fun q : ℝ × Config N =>
      ((q.1, q.2 i, q.2 k) : ℝ × Phase × Phase) := fun i k => by fun_prop
  have hm : ∀ i j : Fin N, i ≠ j → ∀ᵐ q ∂(volume : Measure (ℝ × Config N)),
      q.1 ∈ Ioo (0 : ℝ) T → DifferentiableAt ℝ
        (fun q : ℝ × Config N => e.primP N (mLong e.β e.κ N) q.1 (q.2 i) (q.2 j)) q := by
    intro i j hij
    filter_upwards [hpair _ (hP _ (Or.inl rfl)) i j hij] with q hq hq1
    have h := (hq hq1).comp (f := fun q : ℝ × Config N => ((q.1, q.2 i, q.2 j) : ℝ × Phase × Phase))
      q ((hL i j) q)
    exact h
  have hτ : ∀ i j : Fin N, i ≠ j → ∀ᵐ q ∂(volume : Measure (ℝ × Config N)),
      q.1 ∈ Ioo (0 : ℝ) T → DifferentiableAt ℝ
        (fun q : ℝ × Config N => e.primP N (tauLong e.β e.κ N) q.1 (q.2 i) (q.2 j)) q := by
    intro i j hij
    filter_upwards [hpair _ (hP _ (Or.inr rfl)) i j hij] with q hq hq1
    have h := (hq hq1).comp (f := fun q : ℝ × Config N => ((q.1, q.2 i, q.2 j) : ℝ × Phase × Phase))
      q ((hL i j) q)
    exact h
  have hwa : ∀ i : Fin N, ∀ᵐ q ∂(volume : Measure (ℝ × Config N)), q.1 ∈ Ioo (0 : ℝ) T →
      DifferentiableAt ℝ (fun q : ℝ × Config N => e.weight N q.1 q.2 i) q := by
    intro i
    filter_upwards [measAuxAe_ae_differentiableAt_of_locallyLipschitzOn volume hUN (hw i)]
      with q hq hq1
    exact hq ⟨hq1, mem_univ _⟩
  have hda : ∀ i k : Fin N, i ≠ k → ∀ᵐ q ∂(volume : Measure (ℝ × Config N)),
      q.1 ∈ Ioo (0 : ℝ) T → DifferentiableAt ℝ
        (fun p : ℝ × Phase × Phase => e.dik N p.1 p.2.1 p.2.2) (q.1, q.2 i, q.2 k) :=
    hpairPos _ hd
  have hall : ∀ i j : Fin N, ∀ᵐ q ∂(volume : Measure (ℝ × Config N)), i ≠ j →
      q.1 ∈ Ioo (0 : ℝ) T →
      (DifferentiableAt ℝ
        (fun q : ℝ × Config N => e.primP N (mLong e.β e.κ N) q.1 (q.2 i) (q.2 j)) q ∧
      DifferentiableAt ℝ
        (fun q : ℝ × Config N => e.primP N (tauLong e.β e.κ N) q.1 (q.2 i) (q.2 j)) q ∧
      DifferentiableAt ℝ
        (fun p : ℝ × Phase × Phase => e.dik N p.1 p.2.1 p.2.2) (q.1, q.2 i, q.2 j)) := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun q h => absurd hij h
    · filter_upwards [hm i j hij, hτ i j hij, hda i j hij] with q h1 h2 h3 _ hq1
      exact ⟨h1 hq1, h2 hq1, h3 hq1⟩
  have hall' := ae_all_iff.2 fun i => ae_all_iff.2 (hall i)
  filter_upwards [hall', ae_all_iff.2 hwa] with q hq hwq hq1
  refine ⟨?_, fun i => hwq i hq1, fun i k hik => (hq i k hik hq1).2.2⟩
  intro l hl i j hij
  rcases hl with rfl | rfl
  · exact (hq i j hij hq1).1
  · exact (hq i j hij hq1).2.1

/-! ### Along almost every trajectory -/

/-- **`ExtraDiff` along almost every trajectory, deterministic part** (B.2.1): if `ExtraDiff` holds
a.e. on `(0, T) × Config N` and `F(t, Z̃) = (t, S_t Z̃)` (`orig`) maps null subsets of
`(0, T) × Config N` to null sets, then for a.e. `Z₀` and a.e. `t ∈ (0, T)`, `CutoffNear` at
`(t, Φ_t Z₀)` implies `ExtraDiff` at `(t, tl(t, Φ_t Z₀))`.  Where the cutoff is one at `(t, Z)`,
`IsVelocityChange` gives `Z = S_t(tl t Z)`, so the bad set lies in `F(NonDiff)`; a measurable null
superset and `ae_ae_flow_of_ae_prod` conclude. -/
theorem PairEnv.measAuxAe_extraDiff_along_flow_of (e : PairEnv) {Cb cc c₁ : ℝ} {N : ℕ} {T : ℝ}
    {tl Φ : ℝ → Config N → Config N} (htl : e.IsShiftMap Cb cc c₁ T N tl)
    (hΦ0 : ∀ Z, Φ 0 Z = Z) (hc : Continuous (Function.uncurry Φ))
    (hmp : ∀ t, MeasurePreserving (Φ t) volume volume)
    (hX : ∀ᵐ q ∂(volume : Measure (ℝ × Config N)), q.1 ∈ Ioo (0 : ℝ) T → e.ExtraDiff N q.1 q.2)
    (hnull : ∀ S ⊆ Ioo (0 : ℝ) T ×ˢ (univ : Set (Config N)), volume S = 0 →
      volume ((fun p : ℝ × Config N => (p.1, e.orig N p.1 p.2)) '' S) = 0) :
    ∀ᵐ Z₀ ∂(volume : Measure (Config N)), ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      e.CutoffNear Cb cc N Φ t (Φ t Z₀) → e.ExtraDiff N t (tl t (Φ t Z₀)) := by
  have := config_sigmaFinite N
  set NonDiff := {p : ℝ × Config N | p.1 ∈ Ioo (0 : ℝ) T ∧ ¬ e.ExtraDiff N p.1 p.2}
    with hND_def
  have hND : volume NonDiff = 0 := by
    have h := ae_iff.1 hX
    refine measure_mono_null (fun p hp => ?_) h
    simp only [mem_ofPred_eq, not_imp]
    exact hp
  have hNDsub : NonDiff ⊆ Ioo (0 : ℝ) T ×ˢ (univ : Set (Config N)) :=
    fun p hp => ⟨hp.1, mem_univ _⟩
  set Bad := {q : ℝ × Config N | q.1 ∈ Ioo (0 : ℝ) T ∧
    shiftCutoff e.sctx Cb (cutoffScale e.β N) cc (mLong e.β e.κ N) q.1 q.2 = 1 ∧
    ¬ e.ExtraDiff N q.1 (tl q.1 q.2)} with hBad_def
  have hBad : Bad ⊆ (fun p : ℝ × Config N => (p.1, e.orig N p.1 p.2)) '' NonDiff := by
    rintro q ⟨hq, hcut, hnd⟩
    refine ⟨(q.1, tl q.1 q.2), ⟨hq, hnd⟩, ?_⟩
    obtain ⟨-, hvc⟩ := htl q.1 (Ioo_subset_Icc_self hq) q.2
    show ((q.1, e.orig N q.1 (tl q.1 q.2)) : ℝ × Config N) = q
    refine Prod.ext rfl (funext fun i => ?_)
    obtain ⟨h1, h2⟩ := hvc i
    simp only [PairEnv.orig, shiftInverse]
    refine Prod.ext h1 ?_
    rw [h2, hcut, one_smul, add_sub_cancel_right]
  have hBad0 : volume Bad = 0 := measure_mono_null hBad (hnull _ hNDsub hND)
  obtain ⟨B', hB'sub, hB'm, hB'0⟩ := exists_measurable_superset_of_null hBad0
  have hG : ∀ᵐ p ∂((volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure (Config N))),
      p ∈ B'ᶜ := by
    have h1 : ∀ᵐ p ∂(volume : Measure (ℝ × Config N)), p ∈ B'ᶜ := by
      rw [ae_iff]
      simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using hB'0
    have hprod : (volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure (Config N)) =
        (volume : Measure (ℝ × Config N)).restrict (Ioo (0 : ℝ) T ×ˢ (univ : Set (Config N))) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod]
    exact ae_restrict_of_ae h1
  have h2 := ae_ae_flow_of_ae_prod hc hmp hB'm.compl hG
  filter_upwards [h2] with Z₀ hZ₀
  filter_upwards [hZ₀, ae_restrict_mem measurableSet_Ioo] with t ht htI hcn
  by_contra hnd
  have hcut : shiftCutoff e.sctx Cb (cutoffScale e.β N) cc (mLong e.β e.κ N) t (Φ t Z₀) = 1 := by
    have := hcn.self_of_nhds
    simpa only [sub_self, hΦ0] using this
  exact ht (hB'sub ⟨htI, hcut, hnd⟩)

/-! ### The analytic inputs (left to their own nodes) -/

/-- **`P^m, P^τ` are locally Lipschitz in `(t, z, z')` on `(0, T) × Phase × Phase`** (B.2.1;
risk H; rev3 L1509-1517 "translation of the time integrals").  Informal proof: write
`P^l(t, z, z') = N⁻¹ ∫_t^{t+l} (1 - (σ - t)/l) U_σ(φ_{σ,t} z, φ_{σ,t} z') dσ` (`l < 1`, so
`[t, t + l] ⊂ (0, T + 1)`); `U_σ(a, b)` is locally Lipschitz in `(σ, a, b)` on `[0, T + 1) × ·`:
transport `μ_σ` to the base time `0` as in `measAux_Ukernel_rep`, `K^τ` is Lipschitz (`χ ∈ C²`,
`K_ε` Lipschitz) and bounded, `ψ_σ(z)` is locally Lipschitz in `(σ, z)` (`g_σ = g_0 ∘ φ_{0,σ}`,
`g_0 ∈ C²`, the characteristics `C¹` with locally bounded derivatives, B.2.8, B.2.9); and
`(t, z) ↦ φ_{σ,t} z` is locally Lipschitz uniformly in `σ` on compacts; the moving endpoints and the
weight `1 - (σ - t)/l` contribute bounded terms. -/
theorem PairEnv.measAuxAe_primP_locLip {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) :
    ∀ l, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      LocallyLipschitzOn (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase × Phase)))
        (fun q : ℝ × Phase × Phase => e.primP N l q.1 q.2.1 q.2.2) := by
  intro l hl
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hβ : 1 / 2 ≤ β := hD.β_mem.1
  have hκ : 0 < κ := hD.κ_mem.1
  have hN1' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by have := hS.two_le; omega)
  have hL : 1 < lScale N := Real.one_lt_rpow hN1' (by norm_num)
  have hb : e.β = β := by rw [he]
  have hk : e.κ = κ := by rw [he]
  have hτ1 : tauLong β κ N < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith [gammaExp_pos hβ hκ])
  rcases hl with rfl | rfl
  · exact e.primP_locLip_of_lt_one hD hS he
      (Real.rpow_pos_of_pos (fixedCore_lScale_pos hN1) _)
      (by rw [hb, hk]; exact (measAux_mLong_mem hβ hκ hS.two_le).2)
  · exact e.primP_locLip_of_lt_one hD hS he
      (Real.rpow_pos_of_pos (fixedCore_lScale_pos hN1) _)
      (by rw [hb, hk]; exact hτ1)

/-- **The weights `w_i` are locally Lipschitz in `(t, Z)` on `(0, T) × Config N`** (B.2.1; risk M).
Informal proof: `w_i = χ(D_0⁻¹ ∑_{k≠i} (H + Z^*)_{ik})` with `χ ∈ C²`; `H = I/(1 + I)` and `Z^*` are
interval integrals over a fixed window of smooth functions of the relative position
`R_s = x(φ_{t+s,t} z_i) - x(φ_{t+s,t} z_k)` (`r_0 > 0`, `ε > 0`, so the integrands are smooth with
bounded derivatives in `R`), and `(t, z) ↦ φ_{t+s,t} z` is locally Lipschitz uniformly in `s` on
the window (characteristics `C¹`, B.2.9). -/
theorem PairEnv.measAuxAe_weight_locLip {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) (i : Fin N) :
    LocallyLipschitzOn (Ioo (0 : ℝ) T ×ˢ (univ : Set (Config N)))
      (fun q : ℝ × Config N => e.weight N q.1 q.2 i) := by
  have hβ : e.β = β := by rw [he]
  have hκ : e.κ = κ := by rw [he]
  have hsol : IsClassicalVPSolution e.ω e.f := by rw [he]; exact hS.sol
  have hchar : IsVlasovCharacteristic e.ω e.f e.φ := by rw [he]; exact hS.char
  have hprof : IsCutoffProfile e.χ := by rw [he]; exact hD.profile
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hN0 : (0 : ℝ) < N := by have := hS.two_le; positivity
  have hτ : 0 < tauLong e.β e.κ N := Real.rpow_pos_of_pos (fixedCore_lScale_pos hN1) _
  have hr : 0 < r0Long e.β e.κ N := Real.rpow_pos_of_pos (mul_pos hN0 hτ) _
  have hm : 0 < mLong e.β e.κ N := Real.rpow_pos_of_pos (fixedCore_lScale_pos hN1) _
  have hε : 0 < cutoffScale e.β N := by unfold cutoffScale; positivity
  have h : LocallyLipschitz (fun q : ℝ × Config N => e.weight N q.1 q.2 i) :=
    locLip_of_cboxLip fun T0 ρ hT0 hρ =>
      PairEnv.weight_lip e hsol hchar hprof N hτ hr.ne' hm hε.ne' i hT0 hρ
  exact h.locallyLipschitzOn

/-- **`d_{ik}` is locally Lipschitz in `(t, z, z')` on `(0, T) × Phase × Phase`** (B.2.1; risk H).
Informal proof: `d(t, z, z') = -N⁻¹ ∫_0^m (1 - s/m) K^m(R_{-s}) ds`,
`R_{-s} = x(φ_{t-s,t} z) - x(φ_{t-s,t} z')`; `K^m = χ(|·|/m) K_ε` is Lipschitz (`K_ε` Lipschitz
with constant `C₀ ε⁻³`, bounded on `|x| ≤ 2m`, `χ ∈ C²`), and `(t, z) ↦ φ_{t-s,t} z` is locally
Lipschitz uniformly in `s ∈ [0, m]` (characteristics `C¹`, B.2.9). -/
theorem PairEnv.measAuxAe_dik_locLip {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) :
    LocallyLipschitzOn (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase × Phase)))
      (fun q : ℝ × Phase × Phase => e.dik N q.1 q.2.1 q.2.2) := by
  subst he
  have hN0 : (0 : ℝ) < N := by have := hS.two_le; positivity
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hm : 0 < mLong β κ N :=
    Real.rpow_pos_of_pos (fixedCore_lScale_pos (by have := hS.two_le; omega)) _
  have hC₀ := hS.kernel.nonneg_C₀ hε
  have hK0 : Kε 0 = 0 := by
    have := hS.kernel.odd 0
    rw [neg_zero] at this
    have h2 : (2 : ℝ) • Kε 0 = 0 := by rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have h := AvgCtx.dPair_locLip (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) hS.sol
    hS.char hD.profile (Lk := C₀ * (cutoffScale β N ^ 3)⁻¹) (by positivity)
    (fun x y => hS.kernel.lipschitz x y) hK0 N hm
  exact h.locallyLipschitzOn

/-- **`F(t, Z̃) = (t, S_t Z̃)` is locally Lipschitz on `(0, T) × Config N` if `d` is** (deterministic
part of B.2.1): `S_t Z̃ = (x̃_i, ṽ_i - ∑_{k≠i} d(t, z̃_i, z̃_k))_i` (`orig`, `shiftInverse`,
`velocityShift`; `dik` is the summand by definition), a finite sum of compositions of `d` with the
1-Lipschitz projections `(t, Z̃) ↦ (t, z̃_i, z̃_k)`. -/
theorem PairEnv.measAuxAe_orig_locLip_of (e : PairEnv) {N : ℕ} {T : ℝ}
    (hd : LocallyLipschitzOn (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase × Phase)))
      (fun q : ℝ × Phase × Phase => e.dik N q.1 q.2.1 q.2.2)) :
    LocallyLipschitzOn (Ioo (0 : ℝ) T ×ˢ (univ : Set (Config N)))
      (fun p : ℝ × Config N => (p.1, e.orig N p.1 p.2)) := by
  have hev : ∀ i : Fin N, LipschitzWith 1 (fun p : ℝ × Config N => p.2 i) := fun i =>
    LipschitzWith.of_edist_le fun p q =>
      (edist_le_pi_edist _ _ i).trans (by rw [Prod.edist_eq]; exact le_max_right _ _)
  have hpair : ∀ i k : Fin N, LocallyLipschitzOn (Ioo (0 : ℝ) T ×ˢ (univ : Set (Config N)))
      (fun p : ℝ × Config N => e.dik N p.1 (p.2 i) (p.2 k)) := by
    intro i k
    have hL := LipschitzWith.prod_fst.prodMk ((hev i).prodMk (hev k))
    have h := measAuxAe_locallyLipschitzOn_comp (s := Ioo (0 : ℝ) T ×ˢ (univ : Set (Config N)))
      (f := fun p : ℝ × Config N => (p.1, p.2 i, p.2 k)) hd
      hL.locallyLipschitz.locallyLipschitzOn (fun p hp => ⟨(mem_prod.1 hp).1, mem_univ _⟩)
    exact h
  refine measAuxAe_locallyLipschitzOn_prodMk (LipschitzWith.prod_fst.locallyLipschitz.locallyLipschitzOn) (measAuxAe_locallyLipschitzOn_pi fun i => ?_)
  refine measAuxAe_locallyLipschitzOn_prodMk (((LipschitzWith.prod_fst).comp (hev i)).locallyLipschitz.locallyLipschitzOn) ?_
  refine (((LipschitzWith.prod_snd).comp (hev i)).locallyLipschitz.locallyLipschitzOn).sub ?_
  exact measAuxAe_locallyLipschitzOn_sum _ fun k _ => hpair i k

/-- **`F(t, Z̃) = (t, S_t Z̃)` is locally Lipschitz on `(0, T) × Config N`** (B.2.1; risk M; rev3
L1511 "the implicit change ... has a Lipschitz inverse").  Informal proof:
`S_t Z̃ = (x̃_i, ṽ_i - ∑_{k≠i} d(t, z̃_i, z̃_k))_i` (`orig`, `shiftInverse`, `velocityShift`), a finite
sum of compositions of the locally Lipschitz `d` (`measAuxAe_dik_locLip`) with the coordinate
projections `(t, Z̃) ↦ (t, z̃_i, z̃_k)` (pass to `LocallyLipschitz` on the subtype with
`locallyLipschitzOn_iff_restrict`; sums, products and compositions of locally Lipschitz maps). -/
theorem PairEnv.measAuxAe_orig_locLip {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) :
    LocallyLipschitzOn (Ioo (0 : ℝ) T ×ˢ (univ : Set (Config N)))
      (fun p : ℝ × Config N => (p.1, e.orig N p.1 p.2)) :=
  e.measAuxAe_orig_locLip_of (e.measAuxAe_dik_locLip hD hS he)

/-- **`ExtraDiff` holds a.e. on `(0, T) × Config N`** for the data of §4 (B.2.1):
`measAuxAe_ae_extraDiff_of` with the local Lipschitz bounds. -/
theorem PairEnv.measAuxAe_ae_extraDiff {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) :
    ∀ᵐ q ∂(volume : Measure (ℝ × Config N)), q.1 ∈ Ioo (0 : ℝ) T → e.ExtraDiff N q.1 q.2 :=
  e.measAuxAe_ae_extraDiff_of (e.measAuxAe_primP_locLip hD hS he)
    (e.measAuxAe_weight_locLip hD hS he) (e.measAuxAe_dik_locLip hD hS he)

/-- **`F(t, Z̃) = (t, S_t Z̃)` maps null subsets of `(0, T) × Config N` to null sets** (B.2.1):
`measAuxAe_orig_locLip` and `measAuxAe_addHaar_image_null_of_locallyLipschitzOn`. -/
theorem PairEnv.measAuxAe_null_image_orig {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) :
    ∀ S ⊆ Ioo (0 : ℝ) T ×ˢ (univ : Set (Config N)), volume S = 0 →
      volume ((fun p : ℝ × Config N => (p.1, e.orig N p.1 p.2)) '' S) = 0 := by
  intro S hSU hS0
  have := timeConfig_isAddHaar N
  exact measAuxAe_addHaar_image_null_of_locallyLipschitzOn volume (isOpen_Ioo.prod isOpen_univ)
    (e.measAuxAe_orig_locLip hD hS he) hSU hS0

end CoulombCutoff
