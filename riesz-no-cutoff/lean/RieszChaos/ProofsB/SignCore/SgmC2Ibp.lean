module

public import RieszChaos.ProofsB.SignCore.SgmC2Defs
public import RieszChaos.ProofsB.SignCore.SgmB6
public import RieszChaos.ProofsB.SignCore.SgmC2Bdd
public import RieszChaos.ProofsB.SignCore.SgqCut
public import RieszChaos.ProofsB.SignCore.Sgq9

/-! C2.5: the cut-off and the signed cancellation for one multi-index. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

theorem sgmc2i_smooth {D : CutTrial} {r N : ℕ} (hN : 1 ≤ N) :
    ContDiff ℝ (⊤ : ℕ∞) (sgmG (r := r) D N) := by
  have hpot : ContDiff ℝ (⊤ : ℕ∞) (sgmPot D N) := (sgm_potential D).1 N hN
  unfold sgmG sgmPt
  fun_prop

theorem sgmc2i_list_nodup (r : ℕ) (a : Fin r → Fin 3) :
    ((List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)).map Prod.fst).Nodup := by
  rw [List.map_ofFn]
  exact List.nodup_ofFn.2 fun e f h => by simpa using h

theorem sgmc2i_list_all (r : ℕ) (a : Fin r → Fin 3) :
    ∀ e, e ∈ (List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)).map Prod.fst := by
  intro e
  rw [List.map_ofFn]
  exact List.mem_ofFn.2 ⟨e, rfl⟩

theorem sgmc2i_prod (c : ℝ) (hc : c ≠ 0) {r : ℕ} (f : Fin r → ℝ) :
    ∏ e, f e = c ^ r * ∏ e, (c⁻¹ * f e) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]

/-- The core of C2.5 for a given cut-off `ψ`. -/
theorem sgmc2i_core {D : CutTrial} {r n m N₀ : ℕ} {κ δ δ₀ : ℝ} (P : SgmcPack D r n m κ δ δ₀ N₀)
    (ψ : SgmPar D r N₀ → SgmX r → ℝ) (hψ1 : ∀ p, ∀ x ∈ sgmO δ δ₀ p, ψ p x = 1)
    (hψM : SgqCl (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀) (fun _ _ _ => 1) (fun _ => 1) (r + 2)
      Finset.univ ψ)
    (hψcpt : ∀ p, HasCompactSupport (ψ p)) (hψts : ∀ p, tsupport (ψ p) ⊆ sgmU δ δ₀ p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : SgmPar D r N₀) (a : Fin r → Fin 3),
        ENNReal.ofReal |∫ x, ((List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)).foldr sgqPd
            (sgmG D p.N)) (sgmY n p x) * (∏ e, sgmSym n a e p x) * ψ p x * Real.exp (sgmL p x)| ≤
          ENNReal.ofReal (C * ((p.N : ℝ) ^ κ) ^ r) *
            ((∫⁻ x in sgmO δ δ₀ p, ENNReal.ofReal (|sgmG D p.N (sgmY n p x)| *
                sgmcP D κ m p.blocks p.s (sgmZ p x) * Real.exp (sgmL p x))) +
              ∫⁻ x in (sgmO δ δ₀ p)ᶜ, ENNReal.ofReal
                (|sgmG D p.N (sgmY n p x)| * Real.exp (sgmL p x))) := by
  have hδ : 0 < δ := P.pos.2.1
  have hmaster := fun a : Fin r → Fin 3 =>
    sgq_master (M := r + 2) P.weight (fun p => P.data.beta p)
      (fun p x hx E => P.le_one p x hx E) P.data (P.factor a)
      (fun p => P.smooth p) (fun p x _ i j => rfl) (fun p => P.data.smooth_l p)
      (List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK))
      (sgmc2i_list_nodup r a) (sgmc2i_list_all r a)
      (by simp) hψM
      hψcpt hψts
      (fun p => isOpen_thickening)
      (fun p => thickening_mono (by linarith) _) hψ1
  choose Ca hCa0 hCa using hmaster
  refine ⟨∑ a, Ca a,
    Finset.sum_nonneg fun a _ => hCa0 a, fun p a => ?_⟩
  have hN1 : 1 ≤ p.N := p.hN.2
  have hc0 : 0 < ((p.N : ℝ)) ^ κ := Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) κ
  have hsq := hCa a p (sgmG D p.N) (sgmc2i_smooth hN1)
  have hint : ∫ x, ((List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)).foldr sgqPd
      (sgmG D p.N)) (sgmY n p x) * (∏ e, sgmSym n a e p x) * ψ p x * Real.exp (sgmL p x) =
      ((p.N : ℝ) ^ κ) ^ r * ∫ x, ((List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)).foldr
        sgqPd (sgmG D p.N)) (sgmY n p x) * (ψ p x * ∏ e, (((p.N : ℝ) ^ κ)⁻¹ * sgmSym n a e p x))
        * Real.exp (sgmL p x) := by
    rw [← integral_const_mul]
    congr 1
    funext x
    rw [sgmc2i_prod _ hc0.ne' (fun e => sgmSym n a e p x)]
    ring
  rw [hint, abs_mul, abs_of_nonneg (pow_nonneg hc0.le r),
    ENNReal.ofReal_mul (pow_nonneg hc0.le r)]
  have hT : (∫⁻ x in tsupport (ψ p) \ sgmO δ δ₀ p, ENNReal.ofReal
      (|sgmG D p.N (sgmY n p x)| * Real.exp (sgmL p x))) ≤
      ∫⁻ x in (sgmO δ δ₀ p)ᶜ, ENNReal.ofReal (|sgmG D p.N (sgmY n p x)| * Real.exp (sgmL p x)) :=
    lintegral_mono_set (fun x hx => hx.2)
  have hCle : Ca a ≤ ∑ b, Ca b :=
    Finset.single_le_sum (fun b _ => hCa0 b) (Finset.mem_univ a)
  refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc0.le r)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (add_le_add le_rfl hT)
  rw [mul_comm (∑ b, Ca b)]
  exact mul_le_mul_of_nonneg_left hCle (pow_nonneg hc0.le r)

/-- C2.5 The cut-off and the signed cancellation for one multi-index. -/
theorem sgmc2_ibp {D : CutTrial} {r n m N₀ : ℕ} {κ δ δ₀ : ℝ} (P : SgmcPack D r n m κ δ δ₀ N₀) :
    ∃ ψ : SgmPar D r N₀ → SgmX r → ℝ, (∀ p, Continuous (ψ p)) ∧ (∀ p x, 0 ≤ ψ p x ∧ ψ p x ≤ 1) ∧
      (∀ p, ∀ x ∈ sgmO δ δ₀ p, ψ p x = 1) ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : SgmPar D r N₀) (a : Fin r → Fin 3),
        ENNReal.ofReal |∫ x, ((List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)).foldr sgqPd
            (sgmG D p.N)) (sgmY n p x) * (∏ e, sgmSym n a e p x) * ψ p x * Real.exp (sgmL p x)| ≤
          ENNReal.ofReal (C * ((p.N : ℝ) ^ κ) ^ r) *
            ((∫⁻ x in sgmO δ δ₀ p, ENNReal.ofReal (|sgmG D p.N (sgmY n p x)| *
                sgmcP D κ m p.blocks p.s (sgmZ p x) * Real.exp (sgmL p x))) +
              ∫⁻ x in (sgmO δ δ₀ p)ᶜ, ENNReal.ofReal
                (|sgmG D p.N (sgmY n p x)| * Real.exp (sgmL p x))) := by
  have hδ : 0 < δ := P.pos.2.1
  let _ : MeasurableSpace (SgmPar D r N₀) := ⊤
  obtain ⟨ψ, hψd, hψ01, hψ1, hψts, hψcpt, hψcl, -⟩ :=
    sgq_cutoff hδ (sgmGset (D := D) (r := r) (N₀ := N₀) δ₀)
  obtain ⟨C, hC0, hC⟩ := sgmc2i_core P ψ hψ1 (hψcl _ _)
    (fun p => hψcpt p (sgmc2_bdd δ₀ p)) hψts
  exact ⟨ψ, fun p => (hψd p).continuous, hψ01, hψ1, C, hC0, hC⟩

end RieszChaos.ProofsB
