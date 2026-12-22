module

public import CoulombCutoff.Long.S4Pair.ShortAverageAbsoluteWindow
public import CoulombCutoff.Long.S4Pair.ShortAverageContinuedGraph
public import CoulombCutoff.Long.S4Pair.ShortAverageVerySlow

/-! One retained medium pair carries one measurable envelope per shell and
one edge in the deterministic block graph whenever its window has a visit. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 1200000 in
theorem shortAvg_actual_medium_block {N : ℕ} {K : Pos → Pos} {c : AvgCtx}
    {Φ : ℝ → Config N → Config N}
    (hf : IsClassicalVPSolution c.ω c.f) (hΦ : IsParticleFlow K Φ)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) (hω : c.ω = 1 ∨ c.ω = -1)
    {ts a b J C δ A ε Cv r m M Λ D R : ℝ}
    (hts : 0 ≤ ts) (ha : 0 ≤ a) (hJ : 0 ≤ J) (hbm : b+m ≤ a+J)
    (hC : 1 ≤ C) (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (hCv : 0 < Cv) (hr : 0 < r) (hN : 0 < N) (hm : 0 < m) (hm1 : m ≤ 1)
    (hM : 0 ≤ M) (hMR : m^2*M ≤ r) (hΛ : 0 ≤ Λ)
    (Z₀ : Config N) (i j : Fin N)
    (hclose : ∀ v ∈ Icc (0 : ℝ) ts, ∀ k,
      ‖Φ v Z₀ k - c.φ v 0 (Z₀ k)‖ ≤ δ)
    (hLip : ∀ v ∈ Icc a (a+J), ∀ v' : ℝ, v' = ts ∨ v' ∈ Icc a (a+J) → ∀ u u',
      ‖c.φ v v' u - c.φ v v' u'‖ ≤ C * ‖u-u'‖)
    (hfield : ∀ s ∈ Icc a (a+J), ∀ x, ‖selfField c.ω c.f s x‖ ≤ A)
    (z z' : ℝ → Phase) (H : Set ℝ) (B Gx Gv bx bv : ℝ → ℝ)
    (hmarks : ∀ t ∈ Icc a b, t ∈ H →
      let q := shortAvgExtended Φ c.φ ts Z₀ t i
      let q' := shortAvgExtended Φ c.φ ts Z₀ t j
      (z t).1 = q.1 ∧ (z' t).1 = q'.1 ∧
      ‖z t-q‖ ≤ C*δ ∧ ‖z' t-q'‖ ≤ C*δ ∧
      ‖((z t).2-(z' t).2) - (q.2-q'.2)‖ ≤ ε)
    (hscales : ∀ t ∈ Icc a b, t ∈ H →
      let u := ‖(z t).2-(z' t).2‖
      0 < u ∧ m*M ≤ u ∧ 4*(C*δ)+2*A*J+2*ε ≤ u/2 ∧
      3*r+2*((1+2*C)*(C*δ))*m+2*u*J+2*u ≤ D)
    (hCv' : 3*r+2*((1+2*C)*(C*δ))*m ≤ Cv*r)
    (hR : 3*r+2*((1+2*C)*(C*δ))*m+2*((1+2*C)*(C*δ))*J ≤ R)
    (hpair : ∀ t ∈ Icc a b, t ∈ H →
      let v := ‖(z t).2-(z' t).2‖
      let w := visitTimeR c (3*r) m t (z t) (z' t)
      0 ≤ Gx t ∧ 0 ≤ Gv t ∧ bx t ≤ m*M ∧ bv t ≤ M ∧
      B t ≤ Λ*(v/(N*m*r^2))*w ∧
      Gx t ≤ Λ*((1/r^2+v/r^3)/N)*w ∧ Gv t ≤ Λ*((1/r^2+m*v/r^3)/N)*w) :
    ∃ major : ℝ → ℝ≥0∞, Measurable major ∧
      (∀ t ∈ Icc a b, H.indicator (fun t => ENNReal.ofReal (B t+Gx t*bx t+Gv t*bv t)) t ≤ major t) ∧
      (∫⁻ t in Icc a b, major t) ≤ ENNReal.ofReal ((4*Λ)*(32*Cv/(N*r))) ∧
      (∀ t ∈ Icc a b, t ∈ H → 0 < visitTimeR c (3*r) m t (z t) (z' t) →
        (shortAvgExtended Φ c.φ ts Z₀ a i, shortAvgExtended Φ c.φ ts Z₀ a j) ∈
          shortAvgTubeRel (shortAvgRefPos c.φ a) J D R) := by
  classical
  by_cases hnon : (Icc a b ∩ H).Nonempty
  · obtain ⟨t₁, ht₁, hH₁⟩ := hnon
    let u := (z t₁).2-(z' t₁).2
    let X := fun s => (shortAvgExtended Φ c.φ ts Z₀ s i).1 - (shortAvgExtended Φ c.φ ts Z₀ s j).1
    let V := fun s => (shortAvgExtended Φ c.φ ts Z₀ s i).2 - (shortAvgExtended Φ c.φ ts Z₀ s j).2
    obtain ⟨hu, hMU, hsmall, hD⟩ := hscales t₁ ht₁ hH₁
    have hrep : t₁ ∈ Icc a (a+J) := ⟨ht₁.1, by linarith [ht₁.2]⟩
    have hstart : ‖V t₁-u‖ ≤ ε := by
      rw [norm_sub_rev]
      exact (hmarks t₁ ht₁ hH₁).2.2.2.2
    obtain ⟨hX, hV, hupper⟩ :=
      shortAvgExtended_pair_representative (Φ := Φ) (φ := c.φ)
        hf hΦ hφ hω hts ha hC hδ hA Z₀ i j hclose
        (fun s hs w w' => hLip s hs ts (Or.inl rfl) w w') hfield hrep u hstart (by
          convert hsmall using 1; ring)
    have hc : 0 ≤ 2*((1+2*C)*(C*δ)) := by positivity
    have hvis (t : ℝ) (ht : t ∈ Icc a b) (hHt : t ∈ H)
        (s : ℝ) (hs : s ∈ Icc 0 m)
        (hpos : ‖c.relPos t s (z t) (z' t)‖ ≤ 3*r) :
        t+s ∈ Icc a (a+J) ∧ ‖X (t+s)‖ ≤ Cv*r ∧
        (shortAvgExtended Φ c.φ ts Z₀ a i, shortAvgExtended Φ c.φ ts Z₀ a j) ∈
          shortAvgTubeRel (shortAvgRefPos c.φ a) J D R := by
      have htJ : t+s ∈ Icc a (a+J) := ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
      obtain ⟨hz, hz', hzi, hzj, _⟩ := hmarks t ht hHt
      have hvs (v : ℝ) (hv : v ∈ Icc a (t+s)) :
          ‖V v‖ ≤ 2*‖u‖ := hupper v ⟨hv.1, hv.2.trans htJ.2⟩ (V v) (by
        change ‖V v-V v‖ ≤ ε
        simpa using hε)
      have hmm : t+s-t ≤ m := by linarith [hs.2]
      have hjj : t+s-a ≤ J := by linarith [htJ.2]
      have hcs := mul_le_mul_of_nonneg_left hmm hc
      have hcj := mul_le_mul_of_nonneg_left hjj hc
      have hUj := mul_le_mul_of_nonneg_left hjj (show 0 ≤ 2*‖u‖ from by positivity)
      obtain ⟨hnear, hedge⟩ :=
        shortAvgExtended_shifted_visit_graph (Φ := Φ) (φ := c.φ)
          (t := t) (s := t+s) (ρ := 3*r) (U := 2*‖u‖) (D := D) (R := R)
          hf hΦ hφ hω hts ha ht.1 (by linarith [hs.1]) htJ hC hδ Z₀ i j hclose
          (by
            intro v hv v' hv' w w'
            apply hLip v ⟨hv.1, hv.2.trans htJ.2⟩ v' _ w w'
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv'
            rcases hv' with rfl | rfl | rfl
            · exact Or.inr ⟨le_rfl, by linarith⟩
            · exact Or.inr ⟨ht.1, by linarith [ht.2]⟩
            · exact Or.inl rfl)
          hz hz' hzi hzj hvs hpos (by linarith only [hD, hcs, hUj]) (by linarith only [hR,hcs,hcj])
      exact ⟨htJ, hnear.trans (by linarith only [hCv',hcs]), hedge⟩
    obtain ⟨major, hm₁, hm₂, hm₃⟩ :=
      shortAvg_medium_weighted_block (c := c) (X := X) (V := V) (J := J) u
        hJ hCv hr (by exact_mod_cast hN) hm hm1 hu hM hMU hMR hΛ hX hV
        z z' H B Gx Gv bx bv (fun t ht hHt =>
          ⟨hupper t ⟨ht.1, by linarith [ht.2]⟩ _ (hmarks t ht hHt).2.2.2.2,
            hpair t ht hHt⟩) (fun t ht hHt s hs hpos =>
          let h := hvis t ht hHt s ⟨hs.1.le, hs.2⟩ hpos
          ⟨h.1,h.2.1⟩)
    refine ⟨major, hm₁, hm₂, hm₃, ?_⟩
    intro t ht hHt hw
    obtain ⟨s, hs, hp⟩ := shortAvg_positive_visitTime hw
    exact (hvis t ht hHt s hs hp).2.2
  · refine ⟨fun _ => 0, measurable_const, ?_, by simp, ?_⟩
    · intro t ht
      have hn : t ∉ H := fun h => hnon ⟨t,ht,h⟩
      rw [indicator_of_notMem hn]
    · intro t ht hHt _
      exact (hnon ⟨t,ht,hHt⟩).elim

end CoulombCutoff
