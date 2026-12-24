module

public import ChaosF.Section4.FrameDefs
public import ChaosF.Section7.Proofs.TwoVisitSide
public import ChaosF.Section2.Proofs.LikCharacteristicsTransport

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set
open RepulsiveChaos (paddedWindow markLaw spatialBallConstant spatialBallConstant_pos)
open scoped ENNReal

theorem two_sided_visit_proof (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ (s α a b θ : ℝ), 0 ≤ α → α ≤ a → a ≤ b → b ≤ θ → θ ≤ T → θ - α ≤ 1 / C → (s = a ∨ s = b) → ∀ (w₁ w₂ : Phase) (v w y u : ℝ), 0 < v → 0 < y → v ≤ (b - a) * w → y ≤ (θ - α) * u → w ≤ 1 → u ≤ 1 →
      RepulsiveChaos.markLaw E.f s {ζ | (∃ t ∈ Icc a b, ‖(E.φ t s ζ - E.φ t s w₁).1‖ ≤ v ∧ ‖(E.φ t s ζ - E.φ t s w₁).2‖ ≤ w) ∧ ∃ t ∈ Icc α a ∪ Icc b θ, ‖(E.φ t s ζ - E.φ t s w₂).1‖ ≤ y ∧ ‖(E.φ t s ζ - E.φ t s w₂).2‖ ≤ u} ≤
        ENNReal.ofReal (C * (min y v ^ 2 * max y v * w ^ 2 * u)) := by
  let D := 32768 * |Cf| * spatialBallConstant^2
  let C := 1 + 4 * |Cf| + 2*243*D
  have hball := spatialBallConstant_pos
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC0 : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := by dsimp [C]; linarith [abs_nonneg Cf]
  have hC2 : 4 * |Cf| ≤ C := by dsimp [C]; linarith
  have hC3 : 2*243*D ≤ C := by dsimp [C]; linarith [abs_nonneg Cf]
  refine ⟨C,hC0,?_⟩
  intro E hE hET s α a b θ hα hαa hab hbθ hθ hshort hs w₁ w₂ v w y u hv hy hvw hyu hw₁ hu₁
  have hf := hE.data.toRepulsive
  have hφ := hE.flow
  have hCf : 0 < Cf := hf.C_pos
  have hpad : 0 < pad := hf.pad_pos
  have hΘ : θ ≤ E.T := hET ▸ hθ
  have hI : Icc α θ ⊆ paddedWindow E.T pad := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsI : s ∈ Icc α θ := by rcases hs with rfl | rfl <;> constructor <;> linarith
  have hsa := hI hsI
  obtain ⟨φD, hφD, hDflow⟩ := RepulsiveChaos.referenceFlow_exists hf
  have hm (t : ℝ) (ht : t ∈ paddedWindow E.T pad) (q : ℝ)
      (hq : q ∈ paddedWindow E.T pad) : (markLaw E.f t).map (E.φ q t) = markLaw E.f q := by
    rw [ChaosF.Proofs.lk_ct_eq_reference hf hφ hφD hq ht]
    exact (hDflow q hq t ht).2
  let L := θ-α
  have hL0 : 0 ≤ L := by dsimp [L]; linarith
  have hL1 : L ≤ 1 := by
    apply (show L ≤ 1 / C from hshort).trans
    rw [div_le_one hC0]
    exact hC1
  have hLC : L*C ≤ 1 := (le_div_iff₀ hC0).mp hshort
  have hsmall : Cf*L^2 ≤ 1/4 := by
    have hh := mul_le_mul_of_nonneg_right hC2 hL0
    have hs' := mul_le_mul_of_nonneg_left hL1 (show 0 ≤ Cf*L by positivity)
    rw [abs_of_pos hCf] at hh
    nlinarith
  have hw : 0 < w := by
    by_contra! h
    exact hv.not_ge (hvw.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) h))
  have hu : 0 < u := by
    by_contra! h
    exact hy.not_ge (hyu.trans (mul_nonpos_of_nonneg_of_nonpos hL0 h))
  have hvwL : v ≤ L*w := hvw.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hw.le)
  have hleft := visit_one_side hf hφ hm (s:=s) (a:=α) (b:=θ) (L:=L) (B:=a) (k:=1)
    (h:=b-a) (h':=a-α) hsa hI le_rfl hL0 hsmall (Or.inl rfl)
    (by linarith) (by linarith)
    (fun x hx => by constructor <;> linarith [hx.1,hx.2])
    (fun x hx => by constructor <;> linarith [hx.1,hx.2])
    w₁ w₂ hv hy hw hu hvw hvwL hyu
  have hright := visit_one_side hf hφ hm (s:=s) (a:=α) (b:=θ) (L:=L) (B:=b) (k:=-1)
    (h:=b-a) (h':=θ-b) hsa hI le_rfl hL0 hsmall (Or.inr rfl)
    (by linarith) (by linarith)
    (fun x hx => by constructor <;> linarith [hx.1,hx.2])
    (fun x hx => by constructor <;> linarith [hx.1,hx.2])
    w₁ w₂ hv hy hw hu hvw hvwL hyu
  apply (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add hleft hright).trans ?_))
  · intro z hz
    obtain ⟨⟨t,ht,htx,htv⟩,⟨q,hq,hqx,hqv⟩⟩ := hz
    rcases hq with hq | hq
    · left
      refine ⟨⟨t-a, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩,
        ⟨a-q, ⟨by linarith [hq.2], by linarith [hq.1]⟩, ?_⟩⟩
      · have he : visitClock a 1 (b-a) (t-a) = t := by
          rw [visitClock_eq a 1 (b-a) (show t-a ∈ Icc (0:ℝ) (b-a) from
            ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
          ring
        rw [he]
        exact ⟨htx,htv⟩
      · have he : visitClock a (-1) (a-α) (a-q) = q := by
          rw [visitClock_eq a (-1) (a-α) (show a-q ∈ Icc (0:ℝ) (a-α) from
            ⟨by linarith [hq.2], by linarith [hq.1]⟩)]
          ring
        rw [he]
        exact ⟨hqx,hqv⟩
    · right
      refine ⟨⟨b-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩,
        ⟨q-b, ⟨by linarith [hq.1], by linarith [hq.2]⟩, ?_⟩⟩
      · have he : visitClock b (-1) (b-a) (b-t) = t := by
          rw [visitClock_eq b (-1) (b-a) (show b-t ∈ Icc (0:ℝ) (b-a) from
            ⟨by linarith [ht.2], by linarith [ht.1]⟩)]
          ring
        rw [he]
        exact ⟨htx,htv⟩
      · have he : visitClock b (-(-1)) (θ-b) (q-b) = q := by
          rw [visitClock_eq b (-(-1)) (θ-b) (show q-b ∈ Icc (0:ℝ) (θ-b) from
            ⟨by linarith [hq.1], by linarith [hq.2]⟩)]
          ring
        rw [he]
        exact ⟨hqx,hqv⟩
  · have hmin : 0 ≤ min y v := le_min hy.le hv.le
    have hmax : 0 ≤ max y v := (le_max_left _ _).trans' hy.le
    have hD' : 2*243*(32768*Cf*spatialBallConstant^2) ≤ C := by simpa [D, abs_of_pos hCf] using hC3
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_right hD'
      (show 0 ≤ (min y v)^2 * max y v * w^2 * u by positivity)
    nlinarith

end ChaosF.S7
