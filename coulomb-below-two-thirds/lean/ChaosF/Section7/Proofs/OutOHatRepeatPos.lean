module

public import ChaosF.Section7.Proofs.ArrPositiveMark
public import ChaosF.Section7.Proofs.ArrPositiveSum
public import ChaosF.Section7.Proofs.ArrHatFinal

/-! # Trimming general positive tuple weights under the probe -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical S6 S7
open scoped ENNReal

def out_o_hat_PositiveTest {N n : ℕ} (F : Pred) (L : Restart N) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (O : Finset (Fin N)) (κ C : ℝ) (g : (Fin (n+2) → Phase) → ℝ) (M : ℝ) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ S : Finset (Fin (n+2) → Fin N),
    (∀ e ∈ S, ∀ i, e i ∉ O) →
    (∀ e ∈ S, Function.Injective e ∧ Fine F L false Z y κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
      g (fun j => Z (e j)) ≤ (N:ℝ)^6) →
    ∀ D : ℕ, (∀ i, (S.filter fun e => ∃ j, e j = i).card ≤ D) →
      ∑ e ∈ S, g (fun j => Z (e j)) ≤
        S.card*((N:ℝ)^10)⁻¹ + C*(z/scRf N)^2*M*D

theorem out_o_hat_positive_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → (∃ C, OutRestart P F L C) →
      ∀ (g : (Fin (n+2) → Phase) → ℝ) (M : ℝ), arr_Positive F L false g M →
        F.OffGood N L.I.a a fun Zh ξ =>
          let Z := shift Zh ξ
          ∃ O : Finset (Fin N), (O.card:ℝ) ≤ A*logScale N^m*likelihoodScale N ∧
            out_o_hat_PositiveTest F L Z (arr_hat_y F L χ Zh Z) O κ (A*logScale N^m) g M := by
  have hκ₀ := zero_le_one.trans hκ
  obtain ⟨C,hC,m,N₁,hclass⟩ := arr_hat_class P hP Bs T pad Cf cf κ χ hχ hκ n a ha 6 64 1
  refine ⟨512*C,by positivity,m+1,N₁+3,?_⟩
  intro F N L hN h ho g M hm
  obtain ⟨R,hR,hR',hr,hcover⟩ := arr_positive_grid (N:=N) (by omega)
  have hlog := tcl_log_ge_one N (by omega)
  let l := logScale N
  have hl : 1 ≤ l := st_logScale_one h.two
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hu : Real.log N ≤ l := Real.log_le_log hn (by linarith : (N:ℝ) ≤ 2*N)
  have hM := hm.1
  let Q (r : ↥R) (w : Fin (n+2) → Phase) := r.val ≤ g w
  choose Q' hQ' hshift hmean using fun r : ↥R => arr_positive_mark hm r.val (hr _ r.property)
  have hgood := hclass F N L (by omega) h ho
    (↥R) (by simpa only [Fintype.card_coe] using hR')
    (by simpa only [Fintype.card_coe,pow_one] using hR)
    Q Q' (fun r => M/r.val)
    (fun r => ⟨hQ' r,hshift r,div_nonneg hM (hr _ r.property).le,hmean r⟩)
  refine arr_hat_mono hgood ?_
  intro Zh ξ hZ
  let Z := shift Zh ξ
  let y := arr_hat_y F L χ Zh Z
  obtain ⟨O,hO,hO'⟩ := hZ
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hle : Real.log N ≤ l^(m+1) :=
    hu.trans (by rw [pow_succ]; exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hl))
  refine ⟨O,hO.trans ?_,?_⟩
  · have hu' : (Real.log N)^m ≤ l^(m+1) :=
      (pow_le_pow_left₀ (by linarith) hu _).trans (pow_le_pow_right₀ hl (by omega))
    change _ ≤ 512*C*l^(m+1)*_
    gcongr
    linarith
  intro z hz S havoid hf D hdeg
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hz₀ := hε.trans_le hz.1
  obtain ⟨z',hz',hz₁,hz₂⟩ := tut_shell F.E N hε z hz
  let w (e : Fin (n+2) → Fin N) := g fun j => Z (e j)
  let K := C*((z'/scRf N)^2*M)*D
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine (arr_positive_sum S R w _ K (by positivity : 0 ≤ ((N:ℝ)^10)⁻¹) hK
    (fun _ he => (hr _ he).le) (fun e he hw => hcover _ ⟨hw,(hf e he).2.2⟩) ?_).trans ?_
  · intro x hx
    let R' := S.filter fun e => x ≤ w e
    have hsub : R' ⊆ S := Finset.filter_subset _ _
    have hcount := hO' ⟨x,hx⟩ z' hz' R' (fun e he => havoid e (hsub he))
      (by
        intro e he
        obtain ⟨hi,hfine,_⟩ := hf e (hsub he)
        exact ⟨hi,(tut_shell_fine F N L false Z κ hκ₀ y z z' hz₀ _ hz₁ hz₂ _ _).1 hfine,
          (Finset.mem_filter.mp he).2⟩) D
      (fun v => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hdeg v))
    have hx' := hr x hx
    refine (mul_le_mul_of_nonneg_left hcount hx'.le).trans_eq ?_
    change x*(C*((z'/scRf N)^2*(M/x))*D) = C*((z'/scRf N)^2*M)*D
    field_simp [hx'.ne']
  apply add_le_add le_rfl
  have hr₀ : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hz'₀ := hz₀.le.trans hz₁
  have hR₀ := hR.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
  change 2*R.card*(C*((z'/scRf N)^2*M)*D) ≤ 512*C*l^(m+1)*(z/scRf N)^2*M*D
  calc
    _ ≤ 2*(64*l^(m+1))*(C*((2*z/scRf N)^2*M)*D) := by gcongr
    _ = _ := by ring

end ChaosF.Proofs
