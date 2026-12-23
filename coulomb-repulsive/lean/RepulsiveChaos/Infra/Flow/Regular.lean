module

public import RepulsiveChaos.Infra.Flow.Core
public import CoulombCutoff.Infra.Flow.Liouville

/-! Global regularized particle flow, its group and volume preservation, and bounds. -/

@[expose] public section
namespace RepulsiveChaos

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal

/-- The regularized trajectory solves the global Lipschitz ODE with its given initial condition. -/
def IsRegularTrajectory {N : ℕ} (ε σ η : ℝ) (Z : Config N)
    (γ : ℝ → Config N) : Prop :=
  γ 0 = Z ∧ ∀ t, HasDerivAt γ
    (CoulombCutoff.particleField (continuedForce ε σ η) (γ t)) t

noncomputable def regularFlow {N : ℕ} (ε σ η : ℝ) (t : ℝ) (Z : Config N) : Config N := by
  classical
  exact if h : ∃ γ, IsRegularTrajectory ε σ η Z γ then (Classical.choose h) t else Z

private theorem particleForce_bound {N : ℕ} {K : Pos → Pos} {B : ℝ}
    (hB : 0 ≤ B) (hK : ∀ x, ‖K x‖ ≤ B) (z : Config N) (i : Fin N) :
    ‖CoulombCutoff.particleForce K z i‖ ≤ B := by
  have hn : (0:ℝ) < N := Nat.cast_pos.2 (Fin.pos i)
  unfold CoulombCutoff.particleForce
  rw [norm_smul, norm_inv, Real.norm_natCast]
  have hc : ((Finset.univ.erase i).card:ℝ) ≤ N := by
    exact_mod_cast (Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a:=i)).trans_eq (by simp)
  calc _ ≤ (N:ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ‖K ((z i).1-(z j).1)‖ :=
         mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
       _ ≤ (N:ℝ)⁻¹ * (((Finset.univ.erase i).card:ℝ)*B) := by
         apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
         simpa using Finset.sum_le_sum (fun (j : Fin N) (_ : j ∈ Finset.univ.erase i) => hK ((z i).1-(z j).1))
       _ ≤ (N:ℝ)⁻¹ * (N*B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hB) (inv_nonneg.mpr hn.le)
       _ = B := by field_simp

/-- A generic Lipschitz field from a Lipschitz pair kernel (including the empty system). -/
theorem regular_particleField_lip {N : ℕ} {K : Pos → Pos} {L : NNReal}
    (hK : LipschitzWith L K) :
    LipschitzWith (1+2*L) (CoulombCutoff.particleField (N:=N) K) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_add,NNReal.coe_mul]
  have hZ (i : Fin N) : ‖z i-z' i‖ ≤ ‖z-z'‖ := norm_le_pi_norm (z-z') i
  have hx (i : Fin N) : ‖(z i).1-(z' i).1‖ ≤ ‖z-z'‖ := (norm_fst_le _).trans (hZ i)
  have hv (i : Fin N) : ‖(z i).2-(z' i).2‖ ≤ ‖z-z'‖ := (norm_snd_le _).trans (hZ i)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hf : ‖CoulombCutoff.particleForce K z i-CoulombCutoff.particleForce K z' i‖ ≤ 2*(L:ℝ)*‖z-z'‖ := by
    unfold CoulombCutoff.particleForce
    rw [← smul_sub,← Finset.sum_sub_distrib,norm_smul,norm_inv,Real.norm_natCast]
    have hn : (0:ℝ) < N := Nat.cast_pos.2 (Fin.pos i)
    have hc : ((Finset.univ.erase i).card:ℝ) ≤ N := by
      exact_mod_cast (Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a:=i)).trans_eq (by simp)
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)).trans ?_
    have hp (j : Fin N) : ‖K ((z i).1-(z j).1)-K ((z' i).1-(z' j).1)‖ ≤ 2*(L:ℝ)*‖z-z'‖ := by
      refine (hK.norm_sub_le _ _).trans ?_
      have hh : ‖((z i).1-(z j).1)-((z' i).1-(z' j).1)‖ ≤ 2*‖z-z'‖ := calc
        _ = ‖((z i).1-(z' i).1)-((z j).1-(z' j).1)‖ := by congr 1; abel
        _ ≤ ‖(z i).1-(z' i).1‖+‖(z j).1-(z' j).1‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [hx i,hx j]
      calc _ ≤ (L:ℝ)*(2*‖z-z'‖) := mul_le_mul_of_nonneg_left hh L.2
           _ = _ := by ring
    calc
      _ ≤ (N:ℝ)⁻¹ * (((Finset.univ.erase i).card:ℝ)*(2*(L:ℝ)*‖z-z'‖)) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
        simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ.erase i) => hp j)
      _ ≤ (N:ℝ)⁻¹ * (N*(2*(L:ℝ)*‖z-z'‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) (inv_nonneg.mpr hn.le)
      _ = _ := by field_simp
  change max ‖(z i).2-(z' i).2‖ ‖CoulombCutoff.particleForce K z i-CoulombCutoff.particleForce K z' i‖ ≤ _
  change max ‖(z i).2-(z' i).2‖ ‖CoulombCutoff.particleForce K z i-CoulombCutoff.particleForce K z' i‖ ≤ (1+2*(L:ℝ))*‖z-z'‖
  apply max_le
  · refine (hv i).trans ?_
    calc ‖z-z'‖ = 1*‖z-z'‖ := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (by norm_num) L.2)) (norm_nonneg _)
  · refine hf.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private theorem regular_unique {N : ℕ} {ε σ η : ℝ}
    {L : NNReal} (hL : LipschitzWith L (CoulombCutoff.particleField (N:=N) (continuedForce ε σ η)))
    {Z : Config N} {γ γ' : ℝ → Config N}
    (hγ : IsRegularTrajectory ε σ η Z γ) (hγ' : IsRegularTrajectory ε σ η Z γ') : γ = γ' := by
  funext t
  have h := timedep_dist_le (F:=fun _ => CoulombCutoff.particleField (continuedForce ε σ η))
    (fun _ => hL) hγ.2 hγ'.2 0 t
  simp only [hγ.1,hγ'.1,dist_self,zero_mul] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

/-- The regularized trajectories exist for all times and are unique. -/
theorem regular_trajectory_exists_unique {N : ℕ} {ε σ η : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hη : 0 < η) (hηε : η ≤ ε)
    (Z : Config N) :
    ∃! γ : ℝ → Config N, IsRegularTrajectory ε σ η Z γ := by
  obtain ⟨⟨L,hL⟩,_,_⟩ := continuedForce_bound hε hσ hσ' hη hηε
  have hf := regular_particleField_lip (N:=N) hL
  obtain ⟨Φ,hΦ⟩ := exists_flow_of_lipschitz hf
  refine ⟨fun t => Φ t Z,⟨hΦ.zero Z,hΦ.deriv Z⟩,fun γ hγ => ?_⟩
  exact regular_unique hf hγ ⟨hΦ.zero Z,hΦ.deriv Z⟩

theorem regularFlow_trajectory {N : ℕ} {ε σ η : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hη : 0 < η) (hηε : η ≤ ε)
    (Z : Config N) : IsRegularTrajectory ε σ η Z (fun t => regularFlow ε σ η t Z) := by
  classical
  have he := (regular_trajectory_exists_unique hε hσ hσ' hη hηε Z).exists
  unfold regularFlow
  simp only [dif_pos he]
  exact Classical.choose_spec he

private theorem regular_volume {N : ℕ} {K : Pos → Pos} {L : NNReal} (hK : LipschitzWith L K)
    {Φ : ℝ → Config N → Config N} (hΦ : IsFlow (CoulombCutoff.particleField K) Φ) (t : ℝ) :
    MeasurePreserving (Φ t) (volume : Measure (Config N)) volume := by
  set e := MeasurableEquiv.arrowProdEquivProdArrow Pos Pos (Fin N) with he
  have hmp : MeasurePreserving e (volume : Measure (Config N))
      (volume : Measure ((Fin N → Pos) × (Fin N → Pos))) :=
    measurePreserving_arrowProdEquivProdArrow Pos Pos (Fin N) (fun _ => volume) (fun _ => volume)
  set G : ℝ → (Fin N → Pos) → (Fin N → Pos) := fun _ => particleForceX K with hGdef
  have hGL : ∀ r, LipschitzWith (1+2*L) (G r) := fun r =>
    LipschitzWith.of_dist_le_mul fun X X' => by
      rw [dist_eq_norm,dist_eq_norm]
      have h := (regular_particleField_lip (N:=N) hK).norm_sub_le (fun j => (X j,0)) (fun j => (X' j,0))
      refine le_trans ?_ (h.trans ?_)
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
        exact (norm_snd_le (CoulombCutoff.particleField K (fun j => (X j,0)) i -
          CoulombCutoff.particleField K (fun j => (X' j,0)) i)).trans
          (norm_le_pi_norm (CoulombCutoff.particleField K (fun j => (X j,0)) -
          CoulombCutoff.particleField K (fun j => (X' j,0))) i)
      · gcongr
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        intro i
        simpa [Prod.norm_def] using norm_le_pi_norm (X-X') i
  have hcont : Continuous (fun p : ℝ × (Fin N → Pos) => G p.1 p.2) :=
    (hGL 0).continuous.comp continuous_snd
  set Ψ : ℝ → ℝ → (Fin N → Pos) × (Fin N → Pos) → (Fin N → Pos) × (Fin N → Pos) :=
    fun a b x => e (Φ (a - b) (e.symm x)) with hΨ
  have hfl : IsTimeDepFlow (hamField G) Ψ := by
    refine ⟨fun a x => ?_, fun b x a => ?_⟩
    · simp [hΨ, hΦ.zero]
    · have h1 := ((hΦ.deriv (e.symm x) (a - b)).comp_sub_const a b)
      have h2 := (splitCLM N).hasFDerivAt.comp_hasDerivAt a h1
      convert h2 using 1
      · rfl
      show hamField G a (e (Φ (a - b) (e.symm x))) = _
      generalize Φ (a - b) (e.symm x) = Z
      refine Prod.ext ?_ ?_
      · rfl
      · funext i; rfl
  have hM := hamFlow_measurePreserving hcont hGL hfl t 0
  have hmp' : MeasurePreserving e.symm (volume : Measure ((Fin N → Pos) × (Fin N → Pos)))
      (volume : Measure (Config N)) := hmp.symm e
  have := (hmp'.comp hM).comp hmp
  convert this using 1
  funext Z
  simp [hΨ]

private theorem bound_deriv_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (f' : ℝ → E) (t C : ℝ)
    (hd : ∀ s ∈ uIcc 0 t, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ uIcc 0 t, ‖f' s‖ ≤ C) :
    ‖f t-f 0‖ ≤ |t| * C := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt) hb (convex_uIcc (𝕜:=ℝ) (0:ℝ) t) left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs,mul_comm] using h

/-- Continuity, autonomous group, volume preservation, and uniform speed/displacement bounds. -/
theorem regularFlow_facts {N : ℕ} {ε σ η : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hη : 0 < η) (hηε : η ≤ ε) :
    Continuous (fun p : ℝ × Config N => regularFlow ε σ η p.1 p.2) ∧
    (∀ Z : Config N, regularFlow ε σ η 0 Z = Z) ∧
    (∀ s t (Z : Config N), regularFlow ε σ η s (regularFlow ε σ η t Z) =
      regularFlow ε σ η (s+t) Z) ∧
    (∀ t, MeasurePreserving (regularFlow (N := N) ε σ η t) volume volume) ∧
    (∀ (Z : Config N) (t : ℝ) (i : Fin N),
      ‖(regularFlow ε σ η t Z i).2‖ ≤ ‖(Z i).2‖ + |t| * ε ^ (-2 : ℝ) ∧
      ‖(regularFlow ε σ η t Z i).1 - (Z i).1‖ ≤
        |t| * ‖(Z i).2‖ + t^2 * ε ^ (-2 : ℝ)) := by
  obtain ⟨⟨L,hL⟩,hK,_⟩ := continuedForce_bound hε hσ hσ' hη hηε
  have hLip := regular_particleField_lip (N:=N) hL
  let Φ := regularFlow (N:=N) ε σ η
  have htraj (Z : Config N) := regularFlow_trajectory hε hσ hσ' hη hηε Z
  have hΦ : IsFlow (CoulombCutoff.particleField (continuedForce ε σ η)) Φ :=
    ⟨fun Z => (htraj Z).1,fun Z t => (htraj Z).2 t⟩
  refine ⟨continuous_flow hLip hΦ,hΦ.zero,fun s t z => ?_,regular_volume hL hΦ,fun z t i => ?_⟩
  · have hshift : IsRegularTrajectory ε σ η (Φ t z) (fun s => Φ (s+t) z) := by
      refine ⟨by simp,fun s => ?_⟩
      simpa only [Function.comp_def] using ((hΦ.deriv z (s+t)).comp_add_const s t)
    exact congrFun (regular_unique hLip (htraj (Φ t z)) hshift) s
  · let X := fun t => (Φ t z i).1
    let V := fun t => (Φ t z i).2
    let F := fun t => CoulombCutoff.particleForce (continuedForce ε σ η) (Φ t z) i
    have hX (t : ℝ) : HasDerivAt X (V t) t := by
      have h := ((ContinuousLinearMap.fst ℝ Pos Pos).comp
        (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N => Phase) i)).hasFDerivAt.comp_hasDerivAt t (hΦ.deriv z t)
      exact h
    have hV (t : ℝ) : HasDerivAt V (F t) t := by
      have h := ((ContinuousLinearMap.snd ℝ Pos Pos).comp
        (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N => Phase) i)).hasFDerivAt.comp_hasDerivAt t (hΦ.deriv z t)
      exact h
    have hF (t : ℝ) : ‖F t‖ ≤ ε^(-2:ℝ) := particleForce_bound (Real.rpow_nonneg hε.le _) hK _ _
    have hv (t : ℝ) : ‖V t‖ ≤ ‖(z i).2‖+|t| * ε^(-2:ℝ) := by
      have h := bound_deriv_segment V F t (ε^(-2:ℝ)) (fun s _ => hV s) (fun s _ => hF s)
      have h0 : V 0 = (z i).2 := by simp [V,hΦ.zero]
      calc ‖V t‖ ≤ ‖V t-V 0‖+‖V 0‖ := by
             simpa using norm_add_le (V t-V 0) (V 0)
           _ ≤ |t| * ε^(-2:ℝ) + ‖V 0‖ := add_le_add h le_rfl
           _ = _ := by rw [h0]; ring
    refine ⟨hv t,?_⟩
    have ha (s : ℝ) (hs : s ∈ uIcc 0 t) : |s| ≤ |t| := by
      rcases le_total 0 t with ht|ht
      · rw [uIcc_of_le ht] at hs
        rw [abs_of_nonneg hs.1,abs_of_nonneg ht]
        exact hs.2
      · rw [uIcc_of_ge ht] at hs
        rw [abs_of_nonpos hs.2,abs_of_nonpos ht]
        linarith [hs.1]
    have h := bound_deriv_segment X V t (‖(z i).2‖+|t| * ε^(-2:ℝ)) (fun s _ => hX s)
      (fun s hs => (hv s).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (ha s hs) (Real.rpow_nonneg hε.le _))))
    have h0 : X 0 = (z i).1 := by simp [X,hΦ.zero]
    rw [h0] at h
    calc _ ≤ |t| * (‖(z i).2‖+|t| * ε^(-2:ℝ)) := h
         _ = _ := by rw [mul_add,← mul_assoc,← sq, sq_abs]

end RepulsiveChaos
