module

public import RieszChaos.ProofsB.ZeroSub.ZsbSlice

/-! # Each positive row has the slice properties for classical kernel existence -/
@[expose] public section

open Set RieszChaos.Proofs
open scoped ContDiff

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}

theorem zsb_row_schwartz (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (N : ℕ) : UniformSchwartz T (zsbF hα hf g N) := by
  have hs := zsb_G_schwartz hα hf hg
  refine ⟨(zsb_family hα hf hg).smooth N, fun n k => ?_⟩
  obtain ⟨A,hA,ha⟩ := hf.schwartz.bound n k
  obtain ⟨B,hB,hb⟩ := hs.bound n k
  refine ⟨|1-zovEta N| * A + |zovEta N| * B, by positivity, fun t ht z => ?_⟩
  have he := zlg_comb_norm (n := n) ((hf.schwartz.contDiff t ht).of_le (by simp))
    ((hs.contDiff t ht).of_le (by simp)) (1-zovEta N) (zovEta N) z
  have hz := zero_le_one.trans (one_le_japaneseBracket z)
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg hz k)).trans ?_
  rw [mul_add, mul_left_comm _ |1 - zovEta N|, mul_left_comm _ |zovEta N|]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha t ht z) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hb t ht z) (abs_nonneg _))

theorem zsb_slice (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) {N : ℕ} (hN : 1 ≤ N) : ZsbSlice α T (zsbF hα hf g N) := by
  have H := zsb_family hα hf hg
  have hp := (H.trans N hN).positive
  let F := zsbF hα hf g N
  have hc (t : ℝ) (ht : t ∈ profileTimeInterval T) : ContDiff ℝ 2 (F t) :=
    (H.smooth N t ht).of_le (by norm_num)
  obtain ⟨A,hA,h⟩ := zsb_log_jets H 2 (l := 1/8) (by norm_num) (by norm_num)
  let C := A * (N : ℝ) ^ (4 * (1/8 : ℝ))
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨hf.hT,hp,(H.trans N hN).contDiffOn,fun t ht => (H.prob N t ht).2.1,
    fun t ht => (H.prob N t ht).2.2,zsb_row_schwartz hα hf hg N,
    ⟨C,hC,fun t ht z => ?_⟩, ⟨C,hC,fun t ht z w => ?_⟩⟩
  · rw [zlg_vs_eq F t (hc t ht) (hp t ht)]
    refine (zlg_vs_norm _).trans ?_
    rw [← norm_iteratedFDeriv_one]
    exact h N hN t ht z 1 le_rfl (by decide)
  · rw [zlg_vs_eq F t (hc t ht) (hp t ht), zlg_vs_eq F t (hc t ht) (hp t ht)]
    let L := fun u => Real.log (F t u)
    have hL : ContDiff ℝ 2 L := (hc t ht).log fun x => (hp t ht x).ne'
    have hb : ∀ x ∈ (Set.univ : Set Phase), ‖fderiv ℝ (fderiv ℝ L) x‖ ≤ C := by
      intro x _
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact h N hN t ht x 2 (by decide) le_rfl
    refine (zlg_vs_diff _ _).trans ?_
    exact (Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (zlg_abs_reg hL).2 x) hb convex_univ (mem_univ w) (mem_univ z)).trans
        (mul_le_mul_of_nonneg_left (rk_norm_le_phaseNorm (z - w)).1 hC)

#print axioms zsb_row_schwartz
#print axioms zsb_slice

end RieszChaos.ProofsB
