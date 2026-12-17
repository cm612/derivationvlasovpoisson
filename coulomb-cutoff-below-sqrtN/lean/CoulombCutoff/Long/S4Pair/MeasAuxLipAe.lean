module

public import CoulombCutoff.Long.S4Pair.LipPre
public import CoulombCutoff.Long.S4Pair.MeasAuxLipRel
public import CoulombCutoff.Long.S4Pair.MeasAuxLipWeight
public import CoulombCutoff.Long.S4Pair.MeasAuxLipEnv

/-!
# Local Lipschitz bounds for `P^l`, the weights and `d` (auxiliary to nodes B.2.1, B.4.15)

Auxiliary; realises no numbered statement of rev3.  Moved, unchanged, from `MeasAuxAe` so that
`ADiffAux` (upstream of `AssemblyAux`) can use them: the calculus of locally Lipschitz maps on sets
(`measAuxAe_locallyLipschitzOn_comp`, `_prodMk`, `_pi`, `_sum`) and the analytic inputs
`PairEnv.measAuxAe_primP_locLip`, `PairEnv.measAuxAe_weight_locLip`,
`PairEnv.measAuxAe_dik_locLip`, `PairEnv.measAuxAe_orig_locLip_of`, `PairEnv.measAuxAe_orig_locLip`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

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



end CoulombCutoff
