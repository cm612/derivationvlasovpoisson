module
public import ChaosF.Section6.Proofs.CoarseTreeMean
public import ChaosF.Section3.Proofs.GroupOmit

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal

/-- Omit fewer than `r(m+1)` labels to meet every connected ordered witness
of size `m+1`.  Here the small expected witness count M is arbitrary. -/
theorem coarseTree_omit {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (E : α → α → Prop) (hE : MeasurableSet {p : α × α | E p.1 p.2})
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ∀ x, μ {y | E x y} ≤ ENNReal.ofReal ρ)
    (N m r : ℕ) (hr : 1 ≤ r) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal
        ((Real.exp 1 * ((N:ℝ)^(m+1)*(m+1:ℝ)^m*ρ^m))^r) ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), O.card < r*(m+1) ∧
        ∀ t : Fin (m+1) → Fin N, Function.Injective t →
          (fun j => Z (t j)) ∈ coarseTreeEvent E m → ∃ j, t j ∈ O := by
  classical
  let S := fun (_ : Unit) (n : ℕ) => if n=m then coarseTreeEvent E n else ∅
  let M := (N:ℝ)^(m+1)*(m+1:ℝ)^m*ρ^m
  have hM : ∀ u : Unit, ∑ n ∈ Finset.range (m+1), (N:ℝ)^(n+1)*
      ((Measure.pi fun _ : Fin (n+1) => μ) (S u n)).toReal ≤ M := by
    intro u
    rw [Finset.sum_eq_single m]
    · have hb := coarseTree_mean μ E hE (ENNReal.ofReal ρ) hρ m
      have he : (m+1:ℝ≥0∞)^m*(ENNReal.ofReal ρ)^m = ENNReal.ofReal ((m+1:ℝ)^m*ρ^m) := by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow hρ0]
        rw [ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one,ENNReal.ofReal_natCast,ENNReal.ofReal_one]
      rw [he] at hb
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      rw [ENNReal.toReal_ofReal (by positivity)] at hreal
      simp only [S,if_pos rfl]
      exact (mul_le_mul_of_nonneg_left hreal (by positivity)).trans_eq (by unfold M; ring)
    · intro n hn hne
      simp [S,hne]
    · intro hm
      exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
  obtain ⟨G,hG,hprob,hG'⟩ := group_omit_proof μ (Ty:=Unit) (N:=N) (m₀:=m+1)
    (by omega) S M (by unfold M; positivity) hM 1 r (by decide) hr
  refine ⟨G,hG,?_,?_⟩
  · simpa [M] using hprob
  · intro Z hZ
    obtain ⟨O,hO,hmeet⟩ := hG' Z hZ
    refine ⟨O,by simpa using hO,?_⟩
    intro t ht ht'
    let x : GoTup N (m+1) := ⟨⟨m,Nat.lt_succ_self m⟩, t⟩
    have hB : GoBatch S 1 Z () {x} := by
      refine ⟨by simp, ?_,?_⟩
      · intro y hy
        have hyx := Finset.mem_singleton.mp hy
        subst y
        exact ⟨ht,by change (fun j => Z (t j)) ∈ S () m; simpa only [S,if_pos rfl] using ht'⟩
      · intro y hy z hz hne
        exact (hne ((Finset.mem_singleton.mp hy).trans (Finset.mem_singleton.mp hz).symm)).elim
    obtain ⟨y,hy,j,hj⟩ := hmeet () {x} hB
    have hyx := Finset.mem_singleton.mp hy
    subst y
    exact ⟨j,hj⟩
end ChaosF.Proofs
