module

public import RieszChaos.ProofsB.ZeroSub.ZscJoint
public import RieszChaos.ProofsB.ZeroSub.ZscQuadratic

/-! # Transfer of the regular modulus to the stopped likelihood -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}

theorem zsc_log_modulus (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f))
    (S : ∀ n : ℕ, ℝ → Config n → Config n) (hS : ∀ n, IsRieszParticleFlow α (S n))
    (D : LinearisedData α T f) {m : ℕ} (φ : Fin m → ProcessTest f T)
    (ha : ZsbApprox D F S) (hb : ZsbBackward D F) (hk : ZsbKernelLimit D F) :
    ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, initialProductLaw (F n 0) n
        {z | ∃ s t, s ≤ t ∧ VarSupPrefix Prod.snd M (zsc_sample hf H S hS D φ n z) t ∧
          dist s t < r ∧ ε <
            |(zsc_sample hf H S hS D φ n z t).2 - (zsc_sample hf H S hS D φ n z s).2|} ≤ δ := by
  intro M hM ε hε δ hδ
  obtain ⟨χ, hχ⟩ := exists_smoothCutoff
  obtain ⟨P, hP⟩ := hb χ hχ
  obtain ⟨_, _, hinc, _⟩ := hk.2 χ hχ P hP
  have he : 0 < ε / 3 := by positivity
  have hd := ENNReal.half_pos hδ.ne'
  obtain ⟨R, hw, hR⟩ := ((ha χ hχ P hP M hM _ he _ hd).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨C, hC, hCbound⟩ := hinc R hR
  let X := zsc_sample hf H S hS D φ
  let Y (n : ℕ) (z : Config n) := zsc_quad P hR n z
  obtain ⟨r, hr, hosc⟩ := zsc_quad_modulus H hP hR hC (fun n hn t u => hCbound n hn t t.2 u u.2) he hd
  refine ⟨r, hr, ?_⟩
  filter_upwards [hw hR, eventually_ge_atTop (1 : ℕ)] with n hn hN
  let A : Set (Config n) := {z | ∃ t, VarSupPrefix Prod.snd M (X n z) t ∧
    ε / 3 < |Y n z t - (X n z t).2|}
  let B : Set (Config n) := {z | ∃ s t, s ≤ t ∧ dist s t < r ∧ ε / 3 < |Y n z t - Y n z s|}
  have hA : initialProductLaw (F n 0) n A ≤ δ / 2 := by
    refine (measure_mono_ae ?_).trans (hn hN)
    have hfree : ∀ᵐ z ∂initialProductLaw (F n 0) n, IsCollisionFree z := by
      rw [ae_iff]
      refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero
        (H.meas n 0 (zov_zero_mem H.hT)))
      exact fun z hz => Classical.byContradiction fun h =>
        hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr h)
    filter_upwards [hfree] with z hz
    rintro ⟨t,hpre,ht⟩
    refine ⟨t,t.2,?_,?_⟩
    · intro v hv
      let w : processTimeInterval T := ⟨v, hv.1, hv.2.le.trans t.2.2⟩
      exact (zsc_log_path_eval H (hS n) hz w) ▸ hpre w hv.2
    · change ε / 3 < |zsc_quad P hR n z t - zsc_log_path H (hS n) z t| at ht
      rw [zsc_log_path_eval H (hS n) hz t, zsc_quad, dite_eq_left hN, abs_sub_comm] at ht
      simpa only [sub_add_eq_sub_sub] using ht
  have hsub : {z | ∃ s t, s ≤ t ∧ VarSupPrefix Prod.snd M (X n z) t ∧ dist s t < r ∧
       ε < |(X n z t).2 - (X n z s).2|} ⊆ A ∪ B := by
    rintro z ⟨s, t, hst, hpre, hdist, hlarge⟩
    by_cases hz : z ∈ A
    · exact Or.inl hz
    · have hpreS := varSup_prefix_mono hpre hst
      have ht : |Y n z t - (X n z t).2| ≤ ε / 3 :=
        le_of_not_gt fun ht => hz ⟨t, hpre, ht⟩
      have hs : |Y n z s - (X n z s).2| ≤ ε / 3 :=
        le_of_not_gt fun hs => hz ⟨s, hpreS, hs⟩
      refine Or.inr ⟨s, t, hst, hdist, ?_⟩
      have htri₁ := abs_sub_le (X n z t).2 (Y n z t) (Y n z s)
      have htri₂ := abs_sub_le (X n z t).2 (Y n z s) (X n z s).2
      rw [abs_sub_comm (X n z t).2 (Y n z t)] at htri₁
      linarith
  calc
    _ ≤ initialProductLaw (F n 0) n (A ∪ B) := measure_mono hsub
    _ ≤ initialProductLaw (F n 0) n A + initialProductLaw (F n 0) n B := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hA (hosc n)
    _ = δ := ENNReal.add_halves δ

#print axioms zsc_log_modulus

end RieszChaos.ProofsB
