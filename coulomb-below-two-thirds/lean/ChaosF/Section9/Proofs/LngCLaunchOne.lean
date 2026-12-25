module

public import ChaosF.Section9.Proofs.LngABatchTuple
public import ChaosF.Section3.Proofs.SparseCells

/-! Common omissions for a polynomial family of bounded-mass one-mark launch tests. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

/-- A polynomial family of one-mark tests with normalized mass at most one has uniform counts. -/
theorem lngC_launch_one {ι : Type} [Fintype ι] {N d : ℕ} (a : ℝ) (ha : 0 < a)
    (hN : 2 ≤ N) (hcard : Fintype.card ι ≤ (2 * N) ^ d) (hd : 1 ≤ d) (hdN : (d : ℝ) ≤ logScale N)
    (ν : Measure Phase) [IsProbabilityMeasure ν] (A : ι → Set Phase)
    (hm : ∀ σ, (N : ℝ) * (ν (A σ)).toReal ≤ 1) :
    ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => ν) G ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ (2 * a + 2) * likelihoodScale N ∧
        ∀ σ, ∀ S : Finset (Fin N), (∀ i ∈ S, i ∉ O) → (∀ i ∈ S, Z i ∈ A σ) →
          (S.card : ℝ) ≤ 17 * logScale N ^ 4 := by
  let A' (σ : ι) : Set (Fin 1 → Phase) := {y | y 0 ∈ A σ}
  have hπ (σ : ι) : Measure.pi (fun _ : Fin 1 => ν) (A' σ) = ν (A σ) := by
    have he : A' σ = Set.pi univ (fun _ => A σ) := by
      ext y
      simp [A', Fin.forall_fin_one]
    rw [he, Measure.pi_pi]
    simp
  obtain ⟨G, hG, hgood⟩ := lngA_btuple (w := 1) a ha hN hcard hd hdN (by omega) ν A'
  refine ⟨G, hG, ?_⟩
  intro Z hZ
  obtain ⟨O, hO, hcut⟩ := hgood Z hZ
  refine ⟨O, by simpa only [Nat.cast_one, one_mul] using hO, ?_⟩
  intro σ S hS hhit
  let one (i : Fin N) : Fin 1 ↪ Fin N := ⟨fun _ => i, fun x y _ => by
    apply Fin.ext
    have hx := x.isLt
    have hy := y.isLt
    omega⟩
  have hone : Function.Injective one := by
    intro i j h
    exact congrArg (fun e : Fin 1 ↪ Fin N => e 0) h
  have htest : ∀ e ∈ S.image one, (fun j => Z (e j)) ∈ A' σ := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact hhit i hi
  have hout : ∀ e ∈ S.image one, ∀ j, e j ∉ O := by
    intro e he j
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact hS i hi
  have hdis : ∀ e ∈ S.image one, ∀ e' ∈ S.image one, e ≠ e' → ∀ j j', e j ≠ e' j' := by
    intro e he e' he' hne j j' h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp he'
    exact hne (congrArg one (show i = i' from h))
  have h := hcut σ (S.image one) htest hout hdis
  rw [Finset.card_image_of_injective _ hone, pow_one, hπ] at h
  have hL4 : 1 ≤ logScale N ^ 4 := one_le_pow₀ (st_logScale_one hN)
  have hbound := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) (hm σ))
    (show 0 ≤ 8 * logScale N ^ 4 by linarith)
  linarith only [h, hbound, hL4]

end ChaosF.Proofs
