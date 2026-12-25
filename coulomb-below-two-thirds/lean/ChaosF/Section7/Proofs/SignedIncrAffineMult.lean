module

public import ChaosF.Section7.Proofs.SignedIncrAffineRow
public import ChaosF.Section6.Proofs.RestoreMultiplier

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped NNReal

noncomputable def signedIncrAffineMult {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (i j : Fin N) : ℝ :=
  ∏ k ∈ (Finset.univ.erase i).erase j,
    F.P.χ (gz 2 N*signedIncrAffineLrow (F:=F) s Zh ξ i k) *
      F.P.χ (gz 2 N*signedIncrAffineLrow (F:=F) s Zh ξ j k)

/-- Replace the whole true multiplier by its affine smooth proxy;
the gate witness pays the row sum once. -/
theorem signed_incr_affine_mult_error (P : Prof) (hP : P.Ok) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ ζ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1) (hζ : ∀ k, ‖ζ k‖ ≤ 1)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (K H : ℝ≥0) (hK : LipschitzWith K F.P.φ) (hH : LipschitzWith H F.P.χ)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hR : 0<scRf N) (hτ : 0<scTau N) (hf : 4*scRf N ≤ 2*scYf N)
    (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N)
    (A Λ : ℝ) (S : Finset (Fin N)) (hS : F.Coarse s Zh A Λ S)
    (i j : Fin N) (hi : i ∈ S) (hj : j ∈ S) (hgate : 0<F.mult s (shift Zh ζ) i j),
    |F.mult s (shift Zh ξ) i j-signedIncrAffineMult (F:=F) s Zh ξ i j| ≤ 250000*(H:ℝ)*(1400*(K:ℝ)*(scYv N/scUv N)+C*(4*Cf*scTau N^2))*Λ := by
  obtain ⟨C,hC,hRow⟩ := signed_incr_affine_lrow_compare P hP
  refine ⟨C,hC,?_⟩
  intro F N s Zh ξ ζ hξ hζ Bs T pad Cf cf h K H hK hH hexp hR hτ hf hy hu A Λ S hS i j hi hj hgate
  let Z := shift Zh ξ
  let I := (Finset.univ.erase i).erase j
  let w (l k : Fin N) := F.Bw s Zh (Icc F.α F.θ) l k
  let f (l k : Fin N) := F.P.χ (gz 2 N*F.Lrow s Z l k)
  let g (l k : Fin N) := F.P.χ (gz 2 N*signedIncrAffineLrow (F:=F) s Zh ξ l k)
  let E := 1400*(K:ℝ)*(scYv N/scUv N)+C*(4*Cf*scTau N^2)
  let B := (H:ℝ)*gz 2 N*E
  have hCf : 0 ≤ Cf := h.env.data.C_pos.le
  have hgz : 0<gz 2 N := by
    unfold gz
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := h.two; omega)) _
  have hU : 0<scUv N := by linarith
  have hE : 0 ≤ E := by
    have hyv : 0 ≤ scYv N := Real.rpow_nonneg (Nat.cast_nonneg N) _
    unfold E
    positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hpF : F.P.Ok := h.prof.symm ▸ hP
  have hrow (l k : Fin N) : F.Bw s Zh (Icc F.α F.θ) l k ≤ w l k := le_rfl
  have hdiff (l k : Fin N) : |f l k-g l k| ≤ B*w l k := by
    have hh := hH.dist_le_mul (gz 2 N*F.Lrow s Z l k) (gz 2 N*signedIncrAffineLrow (F:=F) s Zh ξ l k)
    rw [Real.dist_eq,Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg hgz.le] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((hRow s Zh ξ hξ Bs T pad Cf cf h K hK hexp hR (by linarith) (by linarith) hU l k).trans
        (mul_le_mul_of_nonneg_left (hrow l k) hE)) hgz.le) H.coe_nonneg).trans_eq (by unfold B E; ring))
  let a := fun k => f i k*f j k
  let b := fun k => g i k*g j k
  have hfa (l k : Fin N) : f l k ∈ Icc (0:ℝ) 1 := hpF.χ.range _
  have hga (l k : Fin N) : g l k ∈ Icc (0:ℝ) 1 := hpF.χ.range _
  have ha (k : Fin N) : a k ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (hfa i k).1 (hfa j k).1,
    mul_le_one₀ (hfa i k).2 (hfa j k).1 (hfa j k).2⟩
  have hb (k : Fin N) : b k ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (hga i k).1 (hga j k).1,
    mul_le_one₀ (hga i k).2 (hga j k).1 (hga j k).2⟩
  have hh (k : Fin N) : |a k-b k| ≤ B*(w i k+w j k) := by
    unfold a b
    rw [show f i k*f j k-g i k*g j k =
      (f i k-g i k)*f j k+g i k*(f j k-g j k) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hfa j k).1,abs_of_nonneg (hga i k).1]
    exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hfa j k).2).trans (hdiff i k))
      ((mul_le_of_le_one_left (abs_nonneg _) (hga i k).2).trans (hdiff j k))).trans_eq (by ring)
  have hgate' : 0<F.mult s (shift Zh ζ) j i := by rwa [cap_mult_symm]
  have hi' := signed_incr_coarse_row_sum s Zh ζ P Bs T pad Cf cf A Λ h hpF S hS i j hi
    hexp hζ hR hτ hf hy hu hgate
  have hj' := signed_incr_coarse_row_sum s Zh ζ P Bs T pad Cf cf A Λ h hpF S hS j i hj
    hexp hζ hR hτ hf hy hu hgate'
  have hEq : (Finset.univ.erase j).erase i=I := by
    ext k
    simp only [I,Finset.mem_erase,Finset.mem_univ,and_true]
    exact and_comm
  rw [hEq] at hj'
  change |(∏ k ∈ I,a k)-(∏ k ∈ I,b k)| ≤ _
  refine (restore_prod_diff I a b (fun k _ => ha k) (fun k _ => hb k)).trans ?_
  refine (Finset.sum_le_sum (fun k _ => hh k)).trans ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add hi' hj') hB).trans_eq (by
    unfold B E
    field_simp [hgz.ne']
    <;> ring)

end ChaosF.S7
