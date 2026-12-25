module

public import ChaosF.Section9.Proofs.LngCTargetCarrier
public import ChaosF.Section9.Proofs.LngCTargetEnlarge
public import ChaosF.Section9.Proofs.LngCTargetSlab

/-! # Sampling and enlarging a single shell of the final list (L10640–10680) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc)
open S9 Set Classical

/-- The weighted tests before passing from the actual path to the reference. -/
def lngC_Tubes {N : ℕ} (Q : Pm) (m : ℕ) (D : Block N) (H : Entries N) (t z U : ℝ) : Prop :=
  ∃ (k : ℕ) (τ : Fin k → VisitTest) (ω : Fin k → ℝ),
    (∀ e, 0 ≤ ω e ∧ lngC_ShellTubeOk (N := N) Q z U m (τ e)) ∧
    ∑ e, ω e ≤ Q.Lv N * (D.k * (charge N / D.ε) * sc z N / min 1 U) ∧
    ∀ i, i ∉ D.O → ∀ a ∈ Icc 0 t, ∀ b ∈ Icc a t, b ≤ entry D H i →
      shellB D H U a b i ≤
        ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc a b, lngC_ShellTubeHit Q D U i (τ e) u), ω e

theorem lngC_target_resize :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (D : Block N) (H : Entries N)
      (P Q : Pm) (m : ℕ) (t z U x V B A R : ℝ) (s : Fin N → ℝ),
      lngC_Tubes Q m D H t z U → 0 < A → m ≤ P.m → 0 < V →
      lngC_slabLen N z U ≤ V → B ≤ lngC_slabLen N z U * V →
      (∀ y ∈ ({B, V} : Set ℝ), (N : ℝ) ^ (-(P.m : ℝ)) ≤ y ∧ y ≤ (N : ℝ) ^ P.m) →
      Q.Lv N * U + U ≤ P.Lv N * V → Q.Lv N * lngC_width N z U + R * sc (xT+x) N ≤ B →
      (∀ i, 0 ≤ s i) →
      (∀ i, ∀ u ∈ Icc 0 t, u ≤ entry D H i → ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ U) →
      ∃ L : Finset VisitTest,
        (L.card : ℝ) ≤ C * (logScale N *
          (Q.Lv N * (D.k * (charge N / D.ε) * sc z N / min 1 U)) / A + 1) ∧
        (∀ τ ∈ L, LOk P D τ ∧ τ.len = lngC_slabLen N z U ∧ τ.U = V ∧ τ.B = B) ∧
        ∀ i, lngC_Portion D H t R A U x (s i) i →
          ∃ τ ∈ L, ∃ u ∈ Icc (s i) t, Hits P D τ u i := by
  obtain ⟨C, hC, hpick⟩ := lngC_target_carrier
  refine ⟨C, hC, ?_⟩
  intro N hN D H P Q m t z U x V B A R s hlist hA hm hV hL hB hpoly hv hb hs he
  obtain ⟨k, τ, ω, hok, hw, hcov⟩ := hlist
  obtain ⟨I, hi, hh⟩ := hpick N hN D H Q k τ ω _ A t R U x s
    (fun e => (hok e).1) hw hA hcov
  let F := fun e => lngC_resize V B (τ e)
  refine ⟨I.image F, (Nat.cast_le.mpr Finset.card_image_le).trans hi, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hσ
    exact ⟨lngC_target_lok hN P Q D _ _ _ _ _ _ (hok e).2 hm hV hL hB hpoly,
      (hok e).2.2.2.2.1, rfl, rfl⟩
  · intro i hi'
    obtain ⟨e, heI, u, hu, hue, hhit, hpos⟩ := hh i hi'
    have hb' : (τ e).B + R * sc (xT+x) N ≤ B := by
      rw [(hok e).2.2.2.2.2.2]
      exact hb
    exact ⟨F e, Finset.mem_image_of_mem _ heI, u, hu,
      lngC_target_enlarge P Q D (τ e) U B V _ hv hb' i u hhit hpos
        (he i u ⟨(hs i).trans hu.1, hu.2⟩ hue)⟩

end ChaosF.Proofs
