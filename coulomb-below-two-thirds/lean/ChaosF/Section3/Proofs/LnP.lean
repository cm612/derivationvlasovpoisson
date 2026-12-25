module

public import ChaosF.Section3.Proofs.LnB2

/-! # Part F, Section 3: one pair seen from a third particle (prefix `la_`, file LnP)

`B_j(z) = χ(z) T(x - x_j) + ⟪T(x - x_j), v - v_j⟫ grad(z)`; here the vectors `Ta = T(x_i - x_j)`,
`Tb = T(x_l - x_j)`, `n` (a unit vector, `‖n‖ ≤ 1`) enter only through their norms and the
inner products `⟪Ta, n⟫ ≥ 1` (l = j term). The statements are pure algebra on the bounds of `LnB`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

/-- `χ_j (m + S_l + S_j)(χ_i + χ_l) ≤ 8 η_j (η_i + η_l)` on the near range. -/
lemma la_key8 (m χi χl χj ηi ηl ηj Si Sl Sj : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hχi : 0 ≤ χi) (hχl : 0 ≤ χl) (hχj : 0 ≤ χj) (hSl : 0 ≤ Sl) (hSj : 0 ≤ Sj)
    (hχiη : χi ≤ ηi) (hχlη : χl ≤ ηl) (hχjη : χj ≤ ηj)
    (hSiχi : Si * χi ≤ ηi) (hSlχl : Sl * χl ≤ ηl) (hSjχj : Sj * χj ≤ ηj)
    (hSd : Sl ≤ Si + 4) :
    χj * ((m + Sl + Sj) * (χi + χl)) ≤ 8 * ηj * (ηi + ηl) := by
  have hηi : 0 ≤ ηi := le_trans hχi hχiη
  have hηl : 0 ≤ ηl := le_trans hχl hχlη
  have hηj : 0 ≤ ηj := le_trans hχj hχjη
  have h1 : χj * ((m + Sl + Sj) * (χi + χl)) ≤ χj * ((1 + Sl + Sj) * (χi + χl)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hχj
  have h2 : Sl * χi ≤ 5 * ηi := by
    have : Sl * χi ≤ (Si + 4) * χi := mul_le_mul_of_nonneg_right hSd hχi
    nlinarith
  have T1 : χj * (χi + χl) ≤ ηj * (ηi + ηl) :=
    mul_le_mul hχjη (by linarith) (by positivity) hηj
  have T2 : χj * (Sl * χi) ≤ ηj * (5 * ηi) :=
    mul_le_mul hχjη h2 (by positivity) hηj
  have T3 : χj * (Sl * χl) ≤ ηj * ηl :=
    mul_le_mul hχjη hSlχl (by positivity) hηj
  have T4 : (Sj * χj) * (χi + χl) ≤ ηj * (ηi + ηl) :=
    mul_le_mul hSjχj (by linarith) (by positivity) hηj
  have hexp : χj * ((1 + Sl + Sj) * (χi + χl))
      = χj * (χi + χl) + χj * (Sl * χi) + χj * (Sl * χl) + (Sj * χj) * (χi + χl) := by ring
  have hp1 : 0 ≤ ηj * ηi := by positivity
  have hp2 : 0 ≤ ηj * ηl := by positivity
  have hp3 : 0 ≤ ηj * (ηi + ηl) := by positivity
  nlinarith

/-- The velocity term `χ_j ⟪Ta, w⟫ ⟪g, n⟫` in the near range `‖w‖ ≤ u`. -/
lemma la_vel_near (Λ V u χi χj ηi ηj : ℝ) (Ta w g n : Pos) (hV : 0 < V) (hTa : ‖Ta‖ ≤ Λ)
    (hn : ‖n‖ ≤ 1) (hg : ‖g‖ ≤ 4 * χi / V) (hw : ‖w‖ ≤ u) (hχj : 0 ≤ χj) (hχi : 0 ≤ χi) :
    |χj * (inner ℝ Ta w * inner ℝ g n)| ≤ 4 * Λ * (u / V) * χi * χj := by
  have hA : |inner ℝ Ta w| ≤ Λ * u :=
    (abs_real_inner_le_norm Ta w).trans
      (mul_le_mul hTa hw (norm_nonneg _) (le_trans (norm_nonneg _) hTa))
  have hB : |inner ℝ g n| ≤ 4 * χi / V :=
    (abs_real_inner_le_norm g n).trans (by nlinarith [norm_nonneg g])
  rw [abs_mul, abs_mul, abs_of_nonneg hχj]
  have hΛ0 : 0 ≤ Λ := le_trans (norm_nonneg _) hTa
  have hu0 : 0 ≤ u := le_trans (norm_nonneg _) hw
  calc χj * (|inner ℝ Ta w| * |inner ℝ g n|)
      ≤ χj * ((Λ * u) * (4 * χi / V)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA hB (abs_nonneg _) (mul_nonneg hΛ0 hu0)) hχj
    _ = 4 * Λ * (u / V) * χi * χj := by ring

/-- The velocity term in the far range, using `‖w‖ ≤ V(S_i + S_j)`. -/
lemma la_vel_far (Λ V χi χj ηi ηj Si Sj : ℝ) (Ta w g n : Pos) (hV : 0 < V) (hTa : ‖Ta‖ ≤ Λ)
    (hn : ‖n‖ ≤ 1) (hg : ‖g‖ ≤ 4 * χi / V) (hw : ‖w‖ ≤ V * (Si + Sj)) (hχj : 0 ≤ χj)
    (hχi : 0 ≤ χi) (hΛ : 0 ≤ Λ) (hSi : 0 ≤ Si) (hSj : 0 ≤ Sj)
    (hχiη : χi ≤ ηi) (hχjη : χj ≤ ηj) (hSiχi : Si * χi ≤ ηi) (hSjχj : Sj * χj ≤ ηj) :
    |χj * (inner ℝ Ta w * inner ℝ g n)| ≤ 8 * Λ * ηi * ηj := by
  have hηi : 0 ≤ ηi := le_trans hχi hχiη
  have hηj : 0 ≤ ηj := le_trans hχj hχjη
  have hA : |inner ℝ Ta w| ≤ Λ * (V * (Si + Sj)) :=
    (abs_real_inner_le_norm Ta w).trans (mul_le_mul hTa hw (norm_nonneg _) hΛ)
  have hB : |inner ℝ g n| ≤ 4 * χi / V :=
    (abs_real_inner_le_norm g n).trans (by nlinarith [norm_nonneg g])
  rw [abs_mul, abs_mul, abs_of_nonneg hχj]
  have hX : χj * (|inner ℝ Ta w| * |inner ℝ g n|)
      ≤ χj * ((Λ * (V * (Si + Sj))) * (4 * χi / V)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hA hB (abs_nonneg _) (by positivity)) hχj
  have hE : χj * ((Λ * (V * (Si + Sj))) * (4 * χi / V))
      = 4 * Λ * ((Si * χi) * χj + χi * (Sj * χj)) := by
    field_simp
  have h1 : (Si * χi) * χj ≤ ηi * ηj := mul_le_mul hSiχi hχjη hχj hηi
  have h2 : χi * (Sj * χj) ≤ ηi * ηj := mul_le_mul hχiη hSjχj (by positivity) hηi
  have h3 : 4 * Λ * ((Si * χi) * χj + χi * (Sj * χj)) ≤ 4 * Λ * (ηi * ηj + ηi * ηj) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
  linarith


lemma la_vel_pair (H V a t : ℝ) (c : Phase) (hV : 0 < V) (z z' : Phase) :
    ‖z.2 - z'.2‖ ≤ V * (la_Sig H V a c t z + la_Sig H V a c t z') := by
  have h := norm_sub_le (z.2 - c.2) (z'.2 - c.2)
  rw [sub_sub_sub_cancel_right] at h
  have h1 := la_vel_le H V a c t z hV
  have h2 := la_vel_le H V a c t z' hV
  nlinarith

/-- Near range: the pair `{i,l}` seen from `j`, with `u_il ≤ V`. -/
lemma la_pair_near (Λ V u m χi χl χj ηi ηl ηj Si Sl Sj : ℝ) (Ta Tb gi gl wij wlj n : Pos)
    (hV : 0 < V) (hu0 : 0 ≤ u) (hu : u ≤ V) (hm : m = u / V)
    (hTa : ‖Ta‖ ≤ Λ) (hTb : ‖Tb‖ ≤ Λ) (hn : ‖n‖ ≤ 1)
    (hχi : 0 ≤ χi) (hχl : 0 ≤ χl) (hχj : 0 ≤ χj)
    (hχiη : χi ≤ ηi) (hχlη : χl ≤ ηl) (hχjη : χj ≤ ηj)
    (hSi : Si * χi ≤ ηi) (hSl : Sl * χl ≤ ηl) (hSj : Sj * χj ≤ ηj)
    (hSl0 : 0 ≤ Sl) (hSj0 : 0 ≤ Sj) (hSd : Sl ≤ Si + 4)
    (hdchi : |χi - χl| ≤ 4 * m * (χi + χl))
    (hgl : ‖gl‖ ≤ 4 * χl / V)
    (hdg : ‖gi - gl‖ ≤ 42 / V * m * (χi + χl))
    (hwil : ‖wij - wlj‖ ≤ u) (hwl : ‖wlj‖ ≤ V * (Sl + Sj)) :
    1 / 2 * χj * (χi + χl) * inner ℝ (Ta - Tb) n
        - 400 * Λ * m * ηj * (ηi + ηl) - 2 / V * χj * χl * ‖Ta - Tb‖ * (‖wij‖ + ‖wlj‖)
      ≤ χj * inner ℝ (χi • Ta + inner ℝ Ta wij • gi - (χl • Tb + inner ℝ Tb wlj • gl)) n := by
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hm1 : m ≤ 1 := by rw [hm, div_le_one hV]; exact hu
  have hΛ0 : 0 ≤ Λ := le_trans (norm_nonneg _) hTa
  have hηi : 0 ≤ ηi := le_trans hχi hχiη
  have hηl : 0 ≤ ηl := le_trans hχl hχlη
  have hηj : 0 ≤ ηj := le_trans hχj hχjη
  have hu_eq : u = m * V := by rw [hm]; field_simp
  have hw_tri : ‖wij‖ ≤ V * (m + Sl + Sj) := by
    have h := norm_add_le (wij - wlj) wlj
    rw [sub_add_cancel] at h
    have : V * (m + Sl + Sj) = u + V * (Sl + Sj) := by rw [hu_eq]; ring
    linarith
  have hdec : χj * inner ℝ (χi • Ta + inner ℝ Ta wij • gi - (χl • Tb + inner ℝ Tb wlj • gl)) n
      = 1 / 2 * χj * (χi + χl) * inner ℝ (Ta - Tb) n
        + χj * (1 / 2 * (χi - χl) * inner ℝ (Ta + Tb) n)
        + χj * (inner ℝ gl n * (1 / 2 * inner ℝ (Ta - Tb) (wij + wlj)))
        + χj * (inner ℝ gl n * (1 / 2 * inner ℝ (Ta + Tb) (wij - wlj)))
        + χj * (inner ℝ Ta wij * (inner ℝ gi n - inner ℝ gl n)) := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left]
    ring
  -- bounds on the pieces
  have hTT : ‖Ta + Tb‖ ≤ 2 * Λ := by
    have := norm_add_le Ta Tb; linarith
  have hgln : |inner ℝ gl n| ≤ 4 * χl / V :=
    (abs_real_inner_le_norm gl n).trans (by nlinarith [norm_nonneg gl])
  -- piece 1: the difference of the χ's
  have b1 : |χj * (1 / 2 * (χi - χl) * inner ℝ (Ta + Tb) n)| ≤ 4 * Λ * m * χj * (χi + χl) := by
    have hT : |inner ℝ (Ta + Tb) n| ≤ 2 * Λ :=
      (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (Ta + Tb), norm_nonneg n])
    rw [abs_mul, abs_mul, abs_of_nonneg hχj, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have hA : |χi - χl| ≤ 4 * m * (χi + χl) := hdchi
    calc χj * (1 / 2 * |χi - χl| * |inner ℝ (Ta + Tb) n|)
        ≤ χj * (1 / 2 * (4 * m * (χi + χl)) * (2 * Λ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hT (abs_nonneg _)
              (by positivity)) hχj
      _ = 4 * Λ * m * χj * (χi + χl) := by ring
  -- piece 2: the transverse velocity term
  have b2 : |χj * (inner ℝ gl n * (1 / 2 * inner ℝ (Ta + Tb) (wij - wlj)))|
      ≤ 4 * Λ * m * χl * χj := by
    have hB : |inner ℝ (Ta + Tb) (wij - wlj)| ≤ 2 * Λ * u :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hTT hwil (norm_nonneg _) (by linarith))
    rw [abs_mul, abs_mul, abs_of_nonneg hχj, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    calc χj * (|inner ℝ gl n| * (1 / 2 * |inner ℝ (Ta + Tb) (wij - wlj)|))
        ≤ χj * ((4 * χl / V) * (1 / 2 * (2 * Λ * u))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hgln (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity)
              (by positivity)) hχj
      _ = 4 * Λ * m * χl * χj := by rw [hm]; field_simp
  -- piece 3: the error term
  have b3 : -(2 / V * χj * χl * ‖Ta - Tb‖ * (‖wij‖ + ‖wlj‖))
      ≤ χj * (inner ℝ gl n * (1 / 2 * inner ℝ (Ta - Tb) (wij + wlj))) := by
    have hC : |inner ℝ (Ta - Tb) (wij + wlj)| ≤ ‖Ta - Tb‖ * (‖wij‖ + ‖wlj‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
    have hup : |χj * (inner ℝ gl n * (1 / 2 * inner ℝ (Ta - Tb) (wij + wlj)))|
        ≤ 2 / V * χj * χl * ‖Ta - Tb‖ * (‖wij‖ + ‖wlj‖) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hχj, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
      calc χj * (|inner ℝ gl n| * (1 / 2 * |inner ℝ (Ta - Tb) (wij + wlj)|))
          ≤ χj * ((4 * χl / V) * (1 / 2 * (‖Ta - Tb‖ * (‖wij‖ + ‖wlj‖)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hgln (mul_le_mul_of_nonneg_left hC (by norm_num)) (by positivity)
                (by positivity)) hχj
        _ = 2 / V * χj * χl * ‖Ta - Tb‖ * (‖wij‖ + ‖wlj‖) := by ring
    exact (abs_le.mp hup).1
  -- piece 4: the pressure term
  have b4 : |χj * (inner ℝ Ta wij * (inner ℝ gi n - inner ℝ gl n))|
      ≤ 336 * Λ * m * ηj * (ηi + ηl) := by
    have hG : |inner ℝ gi n - inner ℝ gl n| ≤ 42 / V * m * (χi + χl) := by
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hn).trans hdg)
    have hP : |inner ℝ Ta wij| ≤ Λ * (V * (m + Sl + Sj)) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hTa hw_tri (norm_nonneg _) hΛ0)
    have hK := la_key8 m χi χl χj ηi ηl ηj Si Sl Sj hm0 hm1 hχi hχl hχj hSl0 hSj0 hχiη hχlη
      hχjη hSi hSl hSj hSd
    rw [abs_mul, abs_mul, abs_of_nonneg hχj]
    calc χj * (|inner ℝ Ta wij| * |inner ℝ gi n - inner ℝ gl n|)
        ≤ χj * ((Λ * (V * (m + Sl + Sj))) * (42 / V * m * (χi + χl))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hP hG (abs_nonneg _) (by positivity)) hχj
      _ = 42 * Λ * m * (χj * ((m + Sl + Sj) * (χi + χl))) := by field_simp
      _ ≤ 42 * Λ * m * (8 * ηj * (ηi + ηl)) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 336 * Λ * m * ηj * (ηi + ηl) := by ring
  -- comparison of the constants
  have hpos4 : (0:ℝ) ≤ 4 * Λ * m := mul_nonneg (mul_nonneg (by norm_num) hΛ0) hm0
  have hpos0 : 0 ≤ Λ * m * ηj * (ηi + ηl) :=
    mul_nonneg (mul_nonneg (mul_nonneg hΛ0 hm0) hηj) (by linarith)
  have hX1 : χj * (χi + χl) ≤ ηj * (ηi + ηl) := mul_le_mul hχjη (by linarith) (by positivity) hηj
  have hX2 : χl * χj ≤ ηj * (ηi + ηl) := by
    have h1 : χl * χj ≤ ηl * ηj := mul_le_mul hχlη hχjη hχj hηl
    have h2 : 0 ≤ ηj * ηi := mul_nonneg hηj hηi
    linarith [show ηj * (ηi + ηl) = ηj * ηi + ηl * ηj by ring]
  have hc1 : 4 * Λ * m * χj * (χi + χl) ≤ 4 * Λ * m * ηj * (ηi + ηl) := by
    calc 4 * Λ * m * χj * (χi + χl) = 4 * Λ * m * (χj * (χi + χl)) := by ring
      _ ≤ 4 * Λ * m * (ηj * (ηi + ηl)) := mul_le_mul_of_nonneg_left hX1 hpos4
      _ = 4 * Λ * m * ηj * (ηi + ηl) := by ring
  have hc2 : 4 * Λ * m * χl * χj ≤ 4 * Λ * m * ηj * (ηi + ηl) := by
    calc 4 * Λ * m * χl * χj = 4 * Λ * m * (χl * χj) := by ring
      _ ≤ 4 * Λ * m * (ηj * (ηi + ηl)) := mul_le_mul_of_nonneg_left hX2 hpos4
      _ = 4 * Λ * m * ηj * (ηi + ηl) := by ring
  have hc4 : 336 * Λ * m * ηj * (ηi + ηl) ≤ 400 * Λ * m * ηj * (ηi + ηl) := by
    calc 336 * Λ * m * ηj * (ηi + ηl) = 336 * (Λ * m * ηj * (ηi + ηl)) := by ring
      _ ≤ 400 * (Λ * m * ηj * (ηi + ηl)) := mul_le_mul_of_nonneg_right (by norm_num) hpos0
      _ = 400 * Λ * m * ηj * (ηi + ηl) := by ring
  rw [hdec]
  have e1 := (abs_le.mp b1).1
  have e2 := (abs_le.mp b2).1
  have e4 := (abs_le.mp b4).1
  linarith


/-- The velocity term with the cut-off `m = min(u, V)/V`: `|χ_j ⟪Ta, w⟫ ⟪g, n⟫| ≤ 8 Λ m η_i η_j`. -/
lemma la_vel_min (Λ V u χi χj ηi ηj Si Sj : ℝ) (Ta w g n : Pos) (hV : 0 < V)
    (hTa : ‖Ta‖ ≤ Λ) (hn : ‖n‖ ≤ 1) (hg : ‖g‖ ≤ 4 * χi / V) (hw : ‖w‖ ≤ u)
    (hwS : ‖w‖ ≤ V * (Si + Sj)) (hu0 : 0 ≤ u) (hχj : 0 ≤ χj) (hχi : 0 ≤ χi)
    (hΛ : 0 ≤ Λ) (hSi : 0 ≤ Si) (hSj : 0 ≤ Sj)
    (hχiη : χi ≤ ηi) (hχjη : χj ≤ ηj) (hSiχi : Si * χi ≤ ηi) (hSjχj : Sj * χj ≤ ηj) :
    |χj * (inner ℝ Ta w * inner ℝ g n)| ≤ 8 * Λ * (min u V / V) * ηi * ηj := by
  have hηi : 0 ≤ ηi := le_trans hχi hχiη
  have hηj : 0 ≤ ηj := le_trans hχj hχjη
  by_cases hu : u ≤ V
  · rw [min_eq_left hu]
    have h := la_vel_near Λ V u χi χj ηi ηj Ta w g n hV hTa hn hg hw hχj hχi
    have hχχ : χi * χj ≤ ηi * ηj := mul_le_mul hχiη hχjη hχj hηi
    have hq : 0 ≤ Λ * (u / V) := mul_nonneg hΛ (div_nonneg hu0 hV.le)
    calc _ ≤ 4 * Λ * (u / V) * χi * χj := h
      _ = 4 * (Λ * (u / V)) * (χi * χj) := by ring
      _ ≤ 4 * (Λ * (u / V)) * (ηi * ηj) := mul_le_mul_of_nonneg_left hχχ (by positivity)
      _ ≤ 8 * (Λ * (u / V)) * (ηi * ηj) := by
          have := mul_nonneg hq (mul_nonneg hηi hηj); linarith
      _ = 8 * Λ * (u / V) * ηi * ηj := by ring
  · rw [not_le] at hu
    rw [min_eq_right hu.le, div_self hV.ne']
    have h := la_vel_far Λ V χi χj ηi ηj Si Sj Ta w g n hV hTa hn hg hwS hχj hχi hΛ hSi hSj
      hχiη hχjη hSiχi hSjχj
    linarith

/-- The `χ`-difference term of `la_pair`. -/
lemma la_chi_term (Λ m χi χl χj : ℝ) (Ta Tb n : Pos) (hΛ : 0 ≤ Λ) (hm0 : 0 ≤ m) (hχj : 0 ≤ χj)
    (hχi : 0 ≤ χi) (hχl : 0 ≤ χl)
    (hTa : ‖Ta‖ ≤ Λ) (hTb : ‖Tb‖ ≤ Λ) (hn : ‖n‖ ≤ 1)
    (hdchi : |χi - χl| ≤ 4 * m * (χi + χl)) :
    |χj * (1 / 2 * (χi - χl) * inner ℝ (Ta + Tb) n)| ≤ 4 * Λ * m * χj * (χi + χl) := by
  have hTT : ‖Ta + Tb‖ ≤ 2 * Λ := by
    have := norm_add_le Ta Tb; linarith
  have hT : |inner ℝ (Ta + Tb) n| ≤ 2 * Λ :=
    (abs_real_inner_le_norm _ _).trans
      (by nlinarith [norm_nonneg (Ta + Tb), norm_nonneg n])
  rw [abs_mul, abs_mul, abs_of_nonneg hχj, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  calc χj * (1 / 2 * |χi - χl| * |inner ℝ (Ta + Tb) n|)
      ≤ χj * (1 / 2 * (4 * m * (χi + χl)) * (2 * Λ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hdchi (by norm_num)) hT (abs_nonneg _)
            (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hm0)
              (add_nonneg hχi hχl))))
          hχj
    _ = 4 * Λ * m * χj * (χi + χl) := by ring

/-- Far range `u_il > V`: the pair `{i,l}` seen from `j`, without error term. -/
lemma la_pair_far (Λ V m χi χl χj ηi ηl ηj Si Sl Sj : ℝ) (Ta Tb gi gl wij wlj n : Pos)
    (hV : 0 < V) (hm : m = 1)
    (hTa : ‖Ta‖ ≤ Λ) (hTb : ‖Tb‖ ≤ Λ) (hn : ‖n‖ ≤ 1)
    (hχi : 0 ≤ χi) (hχl : 0 ≤ χl) (hχj : 0 ≤ χj)
    (hχiη : χi ≤ ηi) (hχlη : χl ≤ ηl) (hχjη : χj ≤ ηj)
    (hSi : Si * χi ≤ ηi) (hSl : Sl * χl ≤ ηl) (hSj : Sj * χj ≤ ηj)
    (hSi0 : 0 ≤ Si) (hSl0 : 0 ≤ Sl) (hSj0 : 0 ≤ Sj)
    (hdchi : |χi - χl| ≤ 4 * m * (χi + χl))
    (hgi : ‖gi‖ ≤ 4 * χi / V) (hgl : ‖gl‖ ≤ 4 * χl / V)
    (hwi : ‖wij‖ ≤ V * (Si + Sj)) (hwl : ‖wlj‖ ≤ V * (Sl + Sj)) :
    1 / 2 * χj * (χi + χl) * inner ℝ (Ta - Tb) n - 400 * Λ * m * ηj * (ηi + ηl)
      ≤ χj * inner ℝ (χi • Ta + inner ℝ Ta wij • gi - (χl • Tb + inner ℝ Tb wlj • gl)) n := by
  subst hm
  have hΛ0 : 0 ≤ Λ := le_trans (norm_nonneg _) hTa
  have hm0 : (0:ℝ) ≤ 1 := by norm_num
  have hηi : 0 ≤ ηi := le_trans hχi hχiη
  have hηl : 0 ≤ ηl := le_trans hχl hχlη
  have hηj : 0 ≤ ηj := le_trans hχj hχjη
  have hdec : χj * inner ℝ (χi • Ta + inner ℝ Ta wij • gi - (χl • Tb + inner ℝ Tb wlj • gl)) n
      = 1 / 2 * χj * (χi + χl) * inner ℝ (Ta - Tb) n
        + χj * (1 / 2 * (χi - χl) * inner ℝ (Ta + Tb) n)
        + χj * (inner ℝ Ta wij * inner ℝ gi n)
        - χj * (inner ℝ Tb wlj * inner ℝ gl n) := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left]
    ring
  have b1 := la_chi_term Λ 1 χi χl χj Ta Tb n hΛ0 hm0 hχj hχi hχl hTa hTb hn (by simpa using hdchi)
  have bi := la_vel_far Λ V χi χj ηi ηj Si Sj Ta wij gi n hV hTa hn hgi hwi hχj hχi hΛ0 hSi0 hSj0
    hχiη hχjη hSi hSj
  have bl := la_vel_far Λ V χl χj ηl ηj Sl Sj Tb wlj gl n hV hTb hn hgl hwl hχj hχl hΛ0 hSl0 hSj0
    hχlη hχjη hSl hSj
  have hc1 : 4 * Λ * 1 * χj * (χi + χl) ≤ 4 * Λ * 1 * ηj * (ηi + ηl) := by
    have : χj * (χi + χl) ≤ ηj * (ηi + ηl) := mul_le_mul hχjη (by linarith) (by positivity) hηj
    calc 4 * Λ * 1 * χj * (χi + χl) = 4 * Λ * 1 * (χj * (χi + χl)) := by ring
      _ ≤ 4 * Λ * 1 * (ηj * (ηi + ηl)) :=
          mul_le_mul_of_nonneg_left this (mul_nonneg (mul_nonneg (by norm_num) hΛ0) hm0)
      _ = 4 * Λ * 1 * ηj * (ηi + ηl) := by ring
  have hPos : 0 ≤ Λ * ηj * (ηi + ηl) := mul_nonneg (mul_nonneg hΛ0 hηj) (by linarith)
  have hi : 8 * Λ * ηi * ηj ≤ 8 * Λ * ηj * (ηi + ηl) := by
    rw [mul_add]
    linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hΛ0) hηj) hηl]
  have hl : 8 * Λ * ηl * ηj ≤ 8 * Λ * ηj * (ηi + ηl) := by
    rw [mul_add]
    linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hΛ0) hηj) hηi]
  rw [hdec]
  have e1 := (abs_le.mp b1).1
  have e2 := (abs_le.mp bi).1
  have e3 := (abs_le.mp bl).2
  linarith


/-- The `l = j` term: the source `j` acting on `i`. -/
lemma la_partner (Λ V u m χi χj ηi ηj Si Sj F : ℝ) (Ta w gi n : Pos) (hV : 0 < V)
    (hu0 : 0 ≤ u) (hm : m = min u V / V) (hTa : ‖Ta‖ ≤ Λ) (hn : ‖n‖ ≤ 1)
    (hTn : 1 ≤ inner ℝ Ta n) (hgi : ‖gi‖ ≤ 4 * χi / V) (hw : ‖w‖ ≤ u)
    (hwS : ‖w‖ ≤ V * (Si + Sj)) (hχi : 0 ≤ χi) (hχj : 0 ≤ χj) (hF : 0 ≤ F) (hΛ : 0 ≤ Λ)
    (hSi : 0 ≤ Si) (hSj : 0 ≤ Sj) (hχiη : χi ≤ ηi) (hχjη : χj ≤ ηj)
    (hSiχi : Si * χi ≤ ηi) (hSjχj : Sj * χj ≤ ηj) :
    χi * χj * F - 8 * Λ * m * ηi * ηj * F
      ≤ χj * inner ℝ (χi • Ta + inner ℝ Ta w • gi) n * F := by
  have hv := la_vel_min Λ V u χi χj ηi ηj Si Sj Ta w gi n hV hTa hn hgi hw hwS hu0 hχj hχi hΛ
    hSi hSj hχiη hχjη hSiχi hSjχj
  rw [← hm] at hv
  have hv' := (abs_le.mp hv).1
  have hexp : inner ℝ (χi • Ta + inner ℝ Ta w • gi) n
      = χi * inner ℝ Ta n + inner ℝ Ta w * inner ℝ gi n := by
    simp only [inner_add_left, real_inner_smul_left]
  rw [hexp]
  have hX : 0 ≤ χi * χj * F := mul_nonneg (mul_nonneg hχi hχj) hF
  have k1 : χi * χj * F * 1 ≤ χi * χj * F * inner ℝ Ta n := mul_le_mul_of_nonneg_left hTn hX
  have k2 : F * (-(8 * Λ * m * ηi * ηj)) ≤ F * (χj * (inner ℝ Ta w * inner ℝ gi n)) :=
    mul_le_mul_of_nonneg_left hv' hF
  linarith

/-- The pair `{i,l}` seen from `j`, with the error term of `LnB`: `la_pair` of the plan. -/
theorem la_pair (H V a t : ℝ) (c : Phase) (hH : 0 < H) (hV : 0 < V) (hκ : |t - a| ≤ 3 * H)
    (zi zl zj : Phase) (Λ : ℝ) (Ta Tb n : Pos) (hTa : ‖Ta‖ ≤ Λ) (hTb : ‖Tb‖ ≤ Λ)
    (hn : ‖n‖ ≤ 1) :
    1 / 2 * la_chi 1 H V a c t zj * (la_chi 1 H V a c t zi + la_chi 1 H V a c t zl)
        * inner ℝ (Ta - Tb) n
      - 400 * Λ * (min (relSize H zi zl) V / V) * la_chi (1 / 2) H V a c t zj
          * (la_chi (1 / 2) H V a c t zi + la_chi (1 / 2) H V a c t zl)
      - (if relSize H zi zl ≤ V then
          2 / V * la_chi 1 H V a c t zj * la_chi 1 H V a c t zl * ‖Ta - Tb‖
            * (‖zi.2 - zj.2‖ + ‖zl.2 - zj.2‖) else 0)
      ≤ la_chi 1 H V a c t zj * inner ℝ (la_chi 1 H V a c t zi • Ta
            + inner ℝ Ta (zi.2 - zj.2) • la_grad 1 H V a c t zi
            - (la_chi 1 H V a c t zl • Tb + inner ℝ Tb (zl.2 - zj.2) • la_grad 1 H V a c t zl)) n := by
  have hu0 : 0 ≤ relSize H zi zl := by unfold relSize; positivity
  have hdchi := la_chi_diff 1 H V a c t zi zl (by norm_num) (by norm_num) hH hV hκ
  have hdg := la_grad_diff 1 H V a c t zi zl (by norm_num) (by norm_num) hH hV hκ
  have hgi : ‖la_grad 1 H V a c t zi‖ ≤ 4 * la_chi 1 H V a c t zi / V := by
    have h := la_grad_norm_le 1 H V a c t zi (by norm_num) hV hH hκ
    rwa [mul_one] at h
  have hgl : ‖la_grad 1 H V a c t zl‖ ≤ 4 * la_chi 1 H V a c t zl / V := by
    have h := la_grad_norm_le 1 H V a c t zl (by norm_num) hV hH hκ
    rwa [mul_one] at h
  have hwi := la_vel_pair H V a t c hV zi zj
  have hwl := la_vel_pair H V a t c hV zl zj
  by_cases hu : relSize H zi zl ≤ V
  · rw [if_pos hu]
    have hm : min (relSize H zi zl) V / V = relSize H zi zl / V := by rw [min_eq_left hu]
    have hwil : ‖(zi.2 - zj.2) - (zl.2 - zj.2)‖ ≤ relSize H zi zl := by
      rw [sub_sub_sub_cancel_right]
      unfold relSize
      have : 0 ≤ ‖zi.1 - zl.1‖ / H := by positivity
      linarith
    have hSd : la_Sig H V a c t zl ≤ la_Sig H V a c t zi + 4 := by
      have h1 := la_sig_diff_le H V a c t zi zl hH hV hκ
      have h2 : relSize H zi zl / V ≤ 1 := (div_le_one hV).mpr hu
      have h3 := (abs_le.mp h1).1
      linarith
    exact la_pair_near Λ V (relSize H zi zl) (min (relSize H zi zl) V / V)
      (la_chi 1 H V a c t zi) (la_chi 1 H V a c t zl) (la_chi 1 H V a c t zj)
      (la_chi (1 / 2) H V a c t zi) (la_chi (1 / 2) H V a c t zl) (la_chi (1 / 2) H V a c t zj)
      (la_Sig H V a c t zi) (la_Sig H V a c t zl) (la_Sig H V a c t zj) Ta Tb
      (la_grad 1 H V a c t zi) (la_grad 1 H V a c t zl) (zi.2 - zj.2) (zl.2 - zj.2) n
      hV hu0 hu hm hTa hTb hn
      (la_chi_nonneg 1 H V a c t zi) (la_chi_nonneg 1 H V a c t zl)
      (la_chi_nonneg 1 H V a c t zj)
      (la_chi_le_eta H V a c t zi) (la_chi_le_eta H V a c t zl) (la_chi_le_eta H V a c t zj)
      (la_sig_chi_le H V a c t zi) (la_sig_chi_le H V a c t zl) (la_sig_chi_le H V a c t zj)
      (by linarith [la_Sig_ge_one H V a c t zl]) (by linarith [la_Sig_ge_one H V a c t zj]) hSd
      hdchi hgl hdg hwil hwl
  · rw [if_neg hu, sub_zero]
    have hu' : V < relSize H zi zl := not_le.mp hu
    have hm1 : min (relSize H zi zl) V / V = 1 := by
      rw [min_eq_right hu'.le, div_self hV.ne']
    exact la_pair_far Λ V (min (relSize H zi zl) V / V)
      (la_chi 1 H V a c t zi) (la_chi 1 H V a c t zl) (la_chi 1 H V a c t zj)
      (la_chi (1 / 2) H V a c t zi) (la_chi (1 / 2) H V a c t zl) (la_chi (1 / 2) H V a c t zj)
      (la_Sig H V a c t zi) (la_Sig H V a c t zl) (la_Sig H V a c t zj) Ta Tb
      (la_grad 1 H V a c t zi) (la_grad 1 H V a c t zl) (zi.2 - zj.2) (zl.2 - zj.2) n
      hV hm1 hTa hTb hn
      (la_chi_nonneg 1 H V a c t zi) (la_chi_nonneg 1 H V a c t zl)
      (la_chi_nonneg 1 H V a c t zj)
      (la_chi_le_eta H V a c t zi) (la_chi_le_eta H V a c t zl) (la_chi_le_eta H V a c t zj)
      (la_sig_chi_le H V a c t zi) (la_sig_chi_le H V a c t zl) (la_sig_chi_le H V a c t zj)
      (by linarith [la_Sig_ge_one H V a c t zi]) (by linarith [la_Sig_ge_one H V a c t zl])
      (by linarith [la_Sig_ge_one H V a c t zj])
      hdchi hgi hgl hwi hwl

end ChaosF.Proofs
