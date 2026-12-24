module
public import ChaosF.Section9.Proofs.WitnessCatalogue
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal

/-- Finite disjoint-witness event, measurable even for zero labels. -/
theorem witness_event_measurable {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype ι]
    (support : ι → Finset J) (W : ι → Set Ω) (hW : ∀ i, MeasurableSet (W i)) (b : ℕ) :
    MeasurableSet {Z | ∃ s : Finset ι, s.card=b ∧ (s:Set ι).PairwiseDisjoint support ∧ ∀ i ∈ s, Z ∈ W i} := by
  classical
  have he : {Z | ∃ s : Finset ι, s.card=b ∧ (s:Set ι).PairwiseDisjoint support ∧ ∀ i ∈ s, Z ∈ W i} =
      ⋃ s : Finset ι, ⋃ (_ : s.card=b ∧ (s:Set ι).PairwiseDisjoint support), ⋂ i ∈ s, W i := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    aesop
  rw [he]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hW i

/-- Catalogue bound with an arbitrary positive confidence exponent.
The first input is the existing independent disjoint-witness tail (P1). -/
theorem witness_count_generic {α : Type} [MeasurableSpace α]
    (w m : ℕ) (C₀ κ a ρ : ℝ) (hC₀ : 0 < C₀) (hκ : 0 < κ) (ha : 0 < a) (hρ : 0 < ρ)
    (hTail : ∀ (N : ℕ) (ν : Measure α) [IsProbabilityMeasure ν]
      (support : (Fin w ↪ Fin N) → Finset (Fin N)) (V : (Fin w ↪ Fin N) → Set (Fin N → α)),
      (∀ e, MeasurableSet (V e)) →
      (∀ e (Z Z' : Fin N → α), (∀ i ∈ support e, Z i = Z' i) → (Z ∈ V e ↔ Z' ∈ V e)) →
      ∀ b : ℕ, Measure.pi (fun _ : Fin N => ν)
        {Z | ∃ s : Finset (Fin w ↪ Fin N), s.card=b ∧ (s:Set (Fin w ↪ Fin N)).PairwiseDisjoint support ∧ ∀ e ∈ s, Z ∈ V e} ≤
        ENNReal.ofReal ((∑ e, (Measure.pi (fun _ : Fin N => ν) (V e)).toReal)^b/(b.factorial:ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ ν : Measure α, IsProbabilityMeasure ν →
      ∀ (𝒞 : Type) [Fintype 𝒞] (A μ : 𝒞 → ℝ) (W : 𝒞 → Set (Fin w → α)),
      (∀ c, 0 ≤ A c ∧ A c ≤ (N : ℝ) ^ m ∧ 0 ≤ μ c ∧ MeasurableSet (W c)) →
      (∀ s : ℝ, 0 ≤ s → ((Finset.univ.filter fun c => A c ≤ s).card : ℝ) ≤ Real.exp (C₀ * (s + 1) * Real.log (2*(N:ℝ)))) →
      (∀ c, ∑ e : Fin w ↪ Fin N, Measure.pi (fun _ : Fin N => ν) {Z | (fun j => Z (e j)) ∈ W c} ≤ ENNReal.ofReal (μ c)) →
      ∃ G : Set (Fin N → α), (MeasurableSet G ∧ (Measure.pi fun _ : Fin N => ν) Gᶜ ≤ ENNReal.ofReal (Real.exp (-a*(N:ℝ)^ρ))) ∧
      ∀ Z ∈ G, ∀ c, ∀ ℰ : Finset (Fin w ↪ Fin N),
          (∀ e ∈ ℰ, (fun j => Z (e j)) ∈ W c) → (∀ e ∈ ℰ, ∀ e' ∈ ℰ, e ≠ e' → ∀ j j', e j ≠ e' j') →
            (ℰ.card : ℝ) ≤ C * (A c + (N:ℝ)^ρ / Real.log (2*(N:ℝ)) + (N : ℝ) ^ κ * μ c) := by
  classical
  let C := max (Real.exp 1) (2*(2*C₀+a+(m:ℝ)+3)/κ)
  have hC : Real.exp 1 ≤ C := le_max_left _ _
  have hCp : 0 < C := (Real.exp_pos _).trans_le hC
  let K := κ*C/2
  have hK : 2*C₀+a+(m:ℝ)+3 ≤ K := by
    have hh : 2*(2*C₀+a+(m:ℝ)+3)/κ ≤ C := le_max_right _ _
    have hh' := (div_le_iff₀ hκ).mp hh
    dsimp [K]
    nlinarith
  obtain ⟨N₀,hN₀⟩ := witness_scale_eventually ρ hρ
  refine ⟨C,hCp,N₀,?_⟩
  intro N hN₁ hN ν hν 𝒞 _ A μ W hdata hcat hmean
  letI : IsProbabilityMeasure ν := hν
  let P := Measure.pi fun _ : Fin N => ν
  let L := Real.log (2*(N:ℝ))
  let p := (N:ℝ)^ρ
  let support := fun e : Fin w ↪ Fin N => Finset.univ.image e
  let V := fun c (e : Fin w ↪ Fin N) => {Z : Fin N → α | (fun j => Z (e j)) ∈ W c}
  have hV (c : 𝒞) (e : Fin w ↪ Fin N) : MeasurableSet (V c e) :=
    (hdata c).2.2.2.preimage (measurable_pi_iff.mpr fun j => measurable_pi_apply (e j))
  have hdep (c : 𝒞) (e : Fin w ↪ Fin N) (Z Z' : Fin N → α)
      (hZ : ∀ i ∈ support e, Z i=Z' i) : Z ∈ V c e ↔ Z' ∈ V c e := by
    have he : (fun j => Z (e j)) = (fun j => Z' (e j)) := funext fun j =>
      hZ (e j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    unfold V
    simpa only [mem_ofPred_eq,he]
  let threshold := fun c => C*(A c+p/L+(N:ℝ)^κ*μ c)
  let b := fun c => ⌊threshold c⌋₊ + 1
  let B := fun c => {Z | ∃ s : Finset (Fin w ↪ Fin N), s.card=b c ∧
    (s:Set (Fin w ↪ Fin N)).PairwiseDisjoint support ∧ ∀ e ∈ s, Z ∈ V c e}
  have hB (c : 𝒞) : MeasurableSet (B c) := witness_event_measurable support (V c) (hV c) _
  have hb (c : 𝒞) : threshold c < (b c:ℝ) := by simpa only [b,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (threshold c)
  have ht (c : 𝒞) : P (B c) ≤ ENNReal.ofReal (Real.exp (-K*(A c*L+p))) := by
    have hs : ∑ e, (P (V c e)).toReal ≤ μ c := by
      have hs' := hmean c
      change ∑ e, P (V c e) ≤ _ at hs'
      have he : (∑ e, P (V c e)) = ENNReal.ofReal (∑ e,(P (V c e)).toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
        exact Finset.sum_congr rfl fun _ _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [he, ENNReal.ofReal_le_ofReal_iff (hdata c).2.2.1] at hs'
      exact hs'
    apply (hTail N ν support (V c) (hV c) (hdep c) (b c)).trans
    apply ENNReal.ofReal_le_ofReal
    apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hs _) (by positivity))
    exact witness_tail_numeric N (b c) C κ (A c) (μ c) p K hN hκ (hdata c).1 (hdata c).2.2.1 hC (by positivity) rfl (hb c).le
  refine ⟨(⋃ c, B c)ᶜ, ⟨(MeasurableSet.iUnion hB).compl,?_⟩,?_⟩
  · rw [compl_compl]
    exact witness_catalogue_union P N m C₀ a K p A B hN hC₀ ha (hN₀ N hN₁ hN) hK
      (fun c => ⟨(hdata c).1,(hdata c).2.1⟩) hcat ht
  · intro Z hZ c E hE hdis
    by_contra! hh
    have hbE : b c ≤ E.card := by
      have hle : ⌊threshold c⌋₊ < E.card := by
        by_contra! hle
        have hthr : 0 ≤ threshold c := by
          have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
          have hL : 0 < L := Real.log_pos (by linarith)
          dsimp [threshold]
          exact mul_nonneg hCp.le (add_nonneg (add_nonneg (hdata c).1 (div_nonneg (by positivity) hL.le)) (mul_nonneg (by positivity) (hdata c).2.2.1))
        have hn : (E.card:ℝ) ≤ (⌊threshold c⌋₊:ℝ) := by exact_mod_cast hle
        exact (not_le_of_gt hh) (hn.trans (Nat.floor_le hthr))
      exact Nat.succ_le_of_lt hle
    obtain ⟨s,hs,hsc⟩ := Finset.exists_subset_card_eq hbE
    have hd : (s:Set (Fin w ↪ Fin N)).PairwiseDisjoint support := by
      intro e he e' he' hne
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
      obtain ⟨j',_,hj'⟩ := Finset.mem_image.mp hi'
      exact hdis e (hs he) e' (hs he') hne j j' (hj.trans hj'.symm)
    exact hZ (Set.mem_iUnion.mpr ⟨c, s,hsc,hd,fun e he => hE e (hs he)⟩)

end ChaosF.Proofs
