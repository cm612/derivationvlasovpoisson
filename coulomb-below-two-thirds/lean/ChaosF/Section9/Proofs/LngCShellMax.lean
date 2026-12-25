module

public import ChaosF.Section9.Proofs.LngCShellPiece

/-! Stop at target entry and choose a maximizing target for each shell piece. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open S3 (Block Entries)
open S9
open scoped BigOperators

/-- Restriction by a time cutoff preserves integrability. -/
lemma lngC_shell_cutoff_integrable {t c : ℝ} {F : ℝ → ℝ}
    (hF : IntegrableOn F (Ioc 0 t)) :
    IntegrableOn (fun u => if u ≤ c then F u else 0) (Ioc 0 t) := by
  have heq : (fun u => if u ≤ c then F u else 0) = (Iic c).indicator F := by
    funext u
    simp only [Set.indicator, mem_Iic]
  rw [heq]
  exact hF.indicator measurableSet_Iic

/-- A time cutoff clips the upper endpoint, with the empty integral represented by `a..a`. -/
lemma lngC_shell_cutoff_integral {a b c : ℝ} (hab : a ≤ b) (F : ℝ → ℝ) :
    (∫ u in a..b, if u ≤ c then F u else 0) = ∫ u in a..min b (max a c), F u := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (le_min hab (le_max_left _ _))]
  have heq : (fun u => if u ≤ c then F u else 0) = (Iic c).indicator F := by
    funext u
    simp only [Set.indicator, mem_Iic]
  have hs : Ioc a b ∩ Iic c = Ioc a (min b (max a c)) := by
    ext u
    simp only [mem_inter_iff, mem_Ioc, mem_Iic, le_min_iff, le_max_iff]
    constructor
    · rintro ⟨⟨hau, hub⟩, huc⟩
      exact ⟨hau, hub, Or.inr huc⟩
    · rintro ⟨hau, hub, h⟩
      exact ⟨⟨hau, hub⟩, h.resolve_left (not_le_of_gt hau)⟩
  rw [heq, setIntegral_indicator measurableSet_Iic, hs]

/-- Bounds uniform over all target selections control the sum of the piecewise maxima. -/
theorem lngC_shell_max {N k : ℕ} (D : Block N) (H : Entries N) (U a b t K : ℝ)
    (_ha : 0 ≤ a) (hb : a ≤ b) (_ht : b ≤ t) (Q : Fin k → ℝ → Fin N → Prop)
    (_hg : ∀ i, i ∉ D.O → ∀ e, IntegrableOn (lngC_shell_piece D H U (Q e) i) (Ioc 0 t))
    (hc : ∀ j : Fin k → Fin N, (∀ e, j e ∉ D.O) →
      (∑ e, ∫ u in a..min b (max a (entry D H (j e))), lngC_shell_piece D H U (Q e) (j e) u) ≤ K)
    (hK : 0 ≤ K) :
    ∃ w : Fin k → ℝ, (∀ e, 0 ≤ w e) ∧ (∑ e, w e) ≤ K ∧ ∀ i, i ∉ D.O → ∀ e,
      (∫ u in a..b, if u ≤ entry D H i then lngC_shell_piece D H U (Q e) i u else 0) ≤ w e := by
  let A := Finset.univ.filter (fun i : Fin N => i ∉ D.O)
  have hA (i : Fin N) : i ∈ A ↔ i ∉ D.O := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases A.eq_empty_or_nonempty with hnone | hne
  · refine ⟨fun _ => 0, fun _ => le_rfl, by simpa only [Finset.sum_const_zero] using hK, ?_⟩
    intro i hi
    have him := (hA i).2 hi
    rw [hnone] at him
    exact (Finset.notMem_empty _ him).elim
  let F (e : Fin k) (i : Fin N) := ∫ u in a..min b (max a (entry D H i)), lngC_shell_piece D H U (Q e) i u
  have hmax (e : Fin k) : ∃ i ∈ A, ∀ j ∈ A, F e j ≤ F e i := Finset.exists_max_image A (F e) hne
  choose j hj hmaxj using hmax
  refine ⟨fun e => F e (j e), ?_, hc j (fun e => (hA (j e)).1 (hj e)), ?_⟩
  · intro e
    exact intervalIntegral.integral_nonneg_of_forall (le_min hb (le_max_left _ _))
      (lngC_shell_piece_nonneg D H U (Q e) (j e))
  · intro i hi e
    rw [lngC_shell_cutoff_integral hb]
    exact hmaxj e i ((hA i).2 hi)

end ChaosF.Proofs
