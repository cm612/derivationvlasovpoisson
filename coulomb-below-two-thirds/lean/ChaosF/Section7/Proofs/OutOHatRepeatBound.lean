module

public import ChaosF.Section7.Proofs.ArrRepeatPrice
public import ChaosF.Section7.Proofs.ArrRepeatIndex
public import ChaosF.Section7.Proofs.ArrRepeatPoint
public import ChaosF.Section7.Proofs.OutOHatRepeatEvent
public import ChaosF.Section7.Proofs.OutOHatRepeatIndex
public import ChaosF.Section7.Proofs.OutOHatPairs

/-! # Each orientation of the repeated-source contribution -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

private theorem out_o_hat_rep_cancel {N : ℕ} {z R τ B C D : ℝ}
    (hn : (N:ℝ) ≠ 0) (hz : z ≠ 0) (hR : R ≠ 0) :
    charge N / z^2 * (C*(z/R)^2*(B*((N:ℝ)^3*(τ*R^2)*(charge N^2*τ)))*D) =
      (C*B*D)*(τ*(τ)) := by
  unfold charge
  field_simp [hn,hz,hR]
  <;> ring

private theorem out_o_hat_rep_floor {N : ℕ} (hn : 2 ≤ N) (F : Pred)
    (hβ : BetaRange F.E.β) :
    (N:ℝ)⁻¹ ≤ F.E.ε N ∧ (N:ℝ)⁻¹ ≤ scTau N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rw [← Real.rpow_neg_one]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le hN (by linarith [hβ.2])
  · exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [eta])

private theorem out_o_hat_rep_scale {N : ℕ} (hn : 2≤N) (F : Pred)
    (hβ : BetaRange F.E.β) {A B C D z s : ℝ} (hz : F.E.ε N ≤ z) (hs : s≤(N:ℝ)^3)
    (hA : 0≤A) (hB : B∈Ioc 0 A) (hC : C∈Ioc 0 A) (hD : 0≤D) (hd : D ≤ 12*(1+A)^2) :
    charge N / z^2 * (s*((N:ℝ)^10)⁻¹ +
      C*(z/scRf N)^2*(B*((N:ℝ)^3*(scTau N*scRf N^2)*(charge N^2*scTau N)))*D) ≤
      13*(1+A)^4 * scTau N^2 := by
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hnp : 0 < (N:ℝ) := zero_lt_one.trans_le hn₁
  obtain ⟨hε, hτ⟩ := out_o_hat_rep_floor hn F hβ
  have hx : (N:ℝ)⁻¹ ≤ z := hε.trans hz
  have hxp : 0 < z := (inv_pos.mpr hnp).trans_le hx
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hnp _
  have htp : 0 < scTau N := (inv_pos.mpr hnp).trans_le hτ
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hqz : charge N/z^2 ≤ (N:ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hxp)).mpr
    calc
      charge N = (N:ℝ) * ((N:ℝ)⁻¹)^2 := by unfold charge; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) hnp.le
  have hres : charge N / z^2 * (s*((N:ℝ)^10)⁻¹) ≤ scTau N^2 := by
    calc
      _ ≤ charge N / z^2 * ((N:ℝ)^3*((N:ℝ)^10)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity)
      _ ≤ (N:ℝ) * ((N:ℝ)^3*((N:ℝ)^10)⁻¹) := mul_le_mul_of_nonneg_right hqz (by positivity)
      _ = ((N:ℝ)^6)⁻¹ := by field_simp
      _ ≤ ((N:ℝ)^2)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_right₀ hn₁ (by decide))
      _ = ((N:ℝ)⁻¹)^2 := by rw [inv_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hτ _
  let k := (1+A)^4
  have hk : 1 ≤ k := one_le_pow₀ (by linarith)
  have hBD : C*B*D ≤ 12*k := by
    have hc : C ≤ 1+A := hC.2.trans (by linarith)
    have hb : B ≤ 1+A := hB.2.trans (by linarith)
    have hB₀ := hB.1.le
    have hC₀ := hC.1.le
    calc
      _ ≤ (1+A)*(1+A)*(12*(1+A)^2) := by gcongr
      _ = _ := by dsimp [k]; ring
  rw [mul_add, out_o_hat_rep_cancel hnp.ne' hxp.ne' hR.ne']
  have htail := mul_le_mul_of_nonneg_right hBD (show 0 ≤ scTau N * scTau N by positivity)
  dsimp [k] at htail
  have hK : 1 ≤ (1+A)^4 := hk
  have hrest := mul_le_mul_of_nonneg_right hK (sq_nonneg (scTau N))
  nlinarith only [hres,htail,hrest]

private theorem out_o_hat_rep_value {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {pad Cf cf : ℝ}
    {Z : Config N} {κ A : ℝ} {S : Finset (Fin N)}
    (h : arr_WindowSetup F (L.I.from' b) N pad Cf cf) (hd : arr_TubeData F L b Z κ A S)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hh' : L.I.h ≤ 1)
    (j : Fin 3) (e : Fin 3 → Fin N) (he : ∀ i, e i ∈ S)
    (hne : L.I.near F.E b (Z (e 0)) (Z (e 2))) :
    out_o_rep_weight F L b j (fun i => Z (e i)) =
      L.I.pb F.E b (Z (e 0)) (Z (e 2)) * Tw F L b Z (Icc L.I.b L.T') (e j) (e 2) ∧
    out_o_rep_weight F L b j (fun i => Z (e i)) ≤ (N:ℝ)^6 := by
  have hs : arr_rep_speed F L b (n:=1) (4*logScale N^2) (fun i => Z (e i)) :=
    hd.spd _ (he 0) _ (he 1)
  have hbox := arr_rep_box h hd _ _ (he j) (he 2)
  unfold out_o_rep_weight
  rw [ite_eq_left ⟨hs,hne,hbox⟩]
  obtain ⟨hp,hp'⟩ := arr_rep_pb (by have := h.pop; omega) h.env ht hh hh' b (Z (e 0)) (Z (e 2))
  exact ⟨rfl,(mul_le_of_le_one_right hp (min_le_left _ _)).trans hp'⟩

private theorem out_o_hat_rep_degree {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (κ A B z : ℝ)
    (hz : z ∈ Icc (F.E.ε N) (scRho N)) (hd : OutOHatData F L Z y κ A S)
    (hp : ∀ i ∈ S₀, (((S₀.erase i).filter fun k => L.I.near F.E false (Z i) (Z k)).card:ℝ) ≤ B)
    (U : Finset (Fin 3 → Fin N))
    (hu : ∀ e ∈ U, (∀ i, e i ∈ S) ∧
      Fine F L false Z y κ z (Icc L.I.b L.T') (e 0) (e 1) ∧ S7.Ne F L false Z S₀ (e 0) (e 2))
    (v : Fin N) : (U.filter fun e => ∃ i, e i = v).card ≤ 3*(⌈A⌉₊+⌈B⌉₊)^2 := by
  obtain ⟨S', hSS, hC⟩ := hd.coarse
  let R i := ((S₀.erase i).filter fun k => L.I.near F.E false (Z i) (Z k))
  have hR (i k) (h : S7.Ne F L false Z S₀ i k) : k ∈ R i ∧ i ∈ R k := by
    obtain ⟨hi,hk,hne,hn⟩ := h
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm,hk⟩,hn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hi⟩,(pointwise_near_symm L.I F.E false _ _).mp hn⟩⟩
  have hc i (hi : i ∈ S) : (F.ccomp L.I.a Z 20 i).card ≤ ⌈A⌉₊ := by
    exact_mod_cast (hC.comp i (hSS hi)).trans (Nat.le_ceil _)
  have hr i (hi : i ∈ S₀) : (R i).card ≤ ⌈B⌉₊ := by
    exact_mod_cast (hp i hi).trans (Nat.le_ceil _)
  have h := tasm_deg3 (F.ccomp L.I.a Z 20) R ⌈A⌉₊ ⌈B⌉₊ U
    (fun e he => by
      obtain ⟨hm,hf,hn⟩ := hu e he
      obtain ⟨h01,h10⟩ := hd.adj z hz.2 _ (hm 0) _ (hm 1) hf
      exact ⟨h01,h10,(hR _ _ hn).1,(hR _ _ hn).2⟩)
    (fun e he => ⟨hc _ ((hu e he).1 0),hc _ ((hu e he).1 1)⟩)
    (fun e he => ⟨hr _ (hu e he).2.2.1, hr _ (hu e he).2.2.2.1⟩) v
  exact h.trans (Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)))

theorem out_o_hat_rep_bound {N : ℕ} {F : Pred} {L : Restart N} {pad Cf cf : ℝ}
    {Z : Config N} {y : Fin N → Fin N → ℝ → Pos} {κ A B C K z V : ℝ} {S₀ S : Finset (Fin N)}
    (h : arr_WindowSetup F (L.I.from' false) N pad Cf cf) (hok : ∃ M, L.Ok F M)
    (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hB : B ∈ Ioc 0 A) (hC : C ∈ Ioc 0 A) (hK : K ≤ A)
    (htube : arr_TubeData F L false Z κ V S) (hd : OutOHatData F L Z y κ B S)
    (hp : ∀ i ∈ S₀, (((S₀.erase i).filter fun k => L.I.near F.E false (Z i) (Z k)).card:ℝ) ≤ C)
    (j : Fin 3) (htest : out_o_hat_RepTest F L Z y κ K S j) :
    charge N/z^2 * ∑ e ∈ out_o_hat_rep_set F L Z y S₀ S κ z,
      L.I.pb F.E false (Z (e 0)) (Z (e 2)) * Tw F L false Z (Icc L.I.b L.T') (e j) (e 2) ≤
    13*(1+A)^4*scTau N^2 := by
  let U := out_o_hat_rep_set F L Z y S₀ S κ z
  let D := 3*(⌈B⌉₊+⌈C⌉₊)^2
  have hn : 2 ≤ N := by have := h.pop; omega
  obtain ⟨_,ho⟩ := hok
  have ht : L.I.InTime F.E.T :=
    ⟨h.start.trans ho.start,ho.order,(ho.suffix.trans ho.stop).trans h.stop,ho.len⟩
  obtain ⟨hh,hh'⟩ := arr_rep_time hn ho
  obtain ⟨O,hO,R,hR,M,hM,hp'⟩ := htest
  have hu (e) (he : e ∈ U) := (Finset.mem_filter.mp he).2
  have heq (e) (he : e ∈ U) := out_o_hat_rep_value h htube ht hh (hh'.trans h.short)
    j e (hu e he).2.1 (hu e he).2.2.2.2.2.2
  have hsum := hp' z hz U (fun e he i => hO _ ((hu e he).2.1 i))
    (fun e he => ⟨(hu e he).1,(hu e he).2.2.1,(heq e he).2⟩) D
    (out_o_hat_rep_degree F L Z y S₀ S κ B C z hz hd hp U (fun e he => (hu e he).2))
  have hcard : (U.card : ℝ) ≤ (N:ℝ)^3 := by
    have hcard' := Finset.card_le_univ U
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hcard'
    exact_mod_cast hcard'
  have hD : (D:ℝ) ≤ 12*(1+A)^2 := by
    have hle : (⌈B⌉₊:ℝ)+(⌈C⌉₊:ℝ) ≤ 2*(1+A) := by
      linarith only [Nat.ceil_lt_add_one hB.1.le,Nat.ceil_lt_add_one hC.1.le,hB.2,hC.2]
    unfold D
    push_cast
    nlinarith only [pow_le_pow_left₀ (by positivity) hle 2]
  rw [Finset.sum_congr (s₂:=U) rfl (fun e he => (heq e he).1.symm)]
  refine (mul_le_mul_of_nonneg_left hsum (by unfold charge; positivity)).trans ?_
  exact out_o_hat_rep_scale hn F h.env.beta hz.1 hcard (hB.1.le.trans hB.2)
    ⟨hM.1,hM.2.trans hK⟩ ⟨hR.1,hR.2.trans hK⟩ (Nat.cast_nonneg _) hD

end ChaosF.Proofs
