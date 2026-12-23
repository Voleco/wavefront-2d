from fractions import Fraction

import numpy as np
from manim import *

# ============================================================
# Exact Pure-Rational Computation (Matching Lean 4 Core)
# ============================================================


def d_pi(B: int) -> Fraction:
    """Exact rational \tilde{\pi}_B = 4 * ShoelaceArea({R_1(k/B)}_{k=0}^B)."""
    total = Fraction(0, 1)
    for k in range(B):
        num = B * (B * B + k * (k + 1))
        den = (B * B + k * k) * (B * B + (k + 1) * (k + 1))
        total += Fraction(num, den)
    return 4 * total


def d_e(B: int) -> Fraction:
    """Exact rational \tilde{e}_B = (1 + 1/B)^B."""
    return Fraction(B + 1, B) ** B


def cayley_rotor(tau: float) -> np.ndarray:
    """Rational Cayley rotor R_1(tau) on the unit circle."""
    denom = 1.0 + tau * tau
    return np.array([(1.0 - tau * tau) / denom, (2.0 * tau) / denom, 0.0])


def rot_J(pt: np.ndarray, times: int = 1) -> np.ndarray:
    """Native symplectic involution J(U, V) = (-V, U)."""
    u, v = pt[0], pt[1]
    for _ in range(times % 4):
        u, v = -v, u
    return np.array([u, v, 0.0])


def format_e_tex(B: int) -> str:
    val = d_e(B)
    if len(str(val.numerator)) <= 4 and len(str(val.denominator)) <= 4:
        if val.denominator == 1:
            return rf"\tilde{{e}}_{{{B}}} = {val.numerator} \;\in \mathbb{{Q}}"
        return rf"\tilde{{e}}_{{{B}}} = \frac{{{val.numerator}}}{{{val.denominator}}} \;\in \mathbb{{Q}}"
    return rf"\tilde{{e}}_{{{B}}} = \left(\frac{{{B + 1}}}{{{B}}}\right)^{{{B}}} \;\in \mathbb{{Q}}"


def format_pi_tex(B: int) -> str:
    val = d_pi(B)
    if len(str(val.numerator)) <= 4 and len(str(val.denominator)) <= 4:
        if val.denominator == 1:
            return rf"\tilde{{\pi}}_{{{B}}} = {val.numerator} \;\in \mathbb{{Q}}"
        return rf"\tilde{{\pi}}_{{{B}}} = \frac{{{val.numerator}}}{{{val.denominator}}} \;\in \mathbb{{Q}}"
    return rf"\tilde{{\pi}}_{{{B}}} = 4\mathcal{{A}}({4 * B}\text{{-gon}}) \;\in \mathbb{{Q}}"


# ============================================================
# Unified Single-Stage Scene: Discrete Euler Identity (B=1 -> inf)
# ============================================================


class DiscreteEulerScene(Scene):
    def construct(self):
        self.camera.background_color = "#0D1117"

        # --------------------------------------------------------
        # 1. Header
        # --------------------------------------------------------
        title = Text(
            "Structure Before Limit: The Discrete Euler Identity",
            font_size=28,
            weight=BOLD,
            color=WHITE,
        ).to_edge(UP, buff=0.26)

        subtitle = Text(
            "No Reals · No Imaginary Unit i · Exact in ℚ at Every Finite Budget B ≥ 1",
            font_size=15,
            color=GRAY_B,
        ).next_to(title, DOWN, buff=0.08)

        self.play(FadeIn(title, shift=DOWN * 0.15), FadeIn(subtitle), run_time=0.8)

        # --------------------------------------------------------
        # 2. Unified Geometric Stage (Left: F_B = Q[X]/(X^2 + 1))
        # --------------------------------------------------------
        ORIGIN_PT = np.array([-2.65, -0.35, 0.0])
        R = 2.35

        def to_stage(u: float, v: float) -> np.ndarray:
            return ORIGIN_PT + R * np.array([u, v, 0.0])

        # Subtle axes
        x_axis = Line(
            to_stage(-1.26, 0), to_stage(1.26, 0), stroke_color=GRAY_D, stroke_width=1.4
        )
        y_axis = Line(
            to_stage(0, -1.22), to_stage(0, 1.22), stroke_color=GRAY_D, stroke_width=1.4
        )

        # Faint dashed target circle (B -> inf)
        ref_circle = DashedVMobject(
            Circle(
                radius=R, stroke_color=GRAY_C, stroke_width=1.2, stroke_opacity=0.38
            ).move_to(ORIGIN_PT),
            num_dashes=48,
        )

        # Key algebraic anchor points
        pt_1 = Dot(to_stage(1, 0), radius=0.075, color=TEAL_C, z_index=10)
        lbl_1 = MathTex(r"\mathbf{1}_B", font_size=26, color=TEAL_B).next_to(
            pt_1, DR, buff=0.10
        )

        pt_J = Dot(to_stage(0, 1), radius=0.075, color=PURPLE_B, z_index=10)
        lbl_J = MathTex(r"J(\mathbf{1}_B)", font_size=24, color=PURPLE_A).next_to(
            pt_J, UR, buff=0.08
        )

        pt_m1 = Dot(to_stage(-1, 0), radius=0.075, color=GOLD_C, z_index=10)
        lbl_m1 = MathTex(r"\ominus \mathbf{1}_B", font_size=25, color=GOLD_B).next_to(
            pt_m1, DL, buff=0.10
        )

        pt_0 = Dot(ORIGIN_PT, radius=0.055, color=WHITE, z_index=10)

        stage_label = MathTex(
            r"\mathcal{F}_B \cong \mathbb{Q}[X]/(X^2 + 1)",
            font_size=22,
            color=GRAY_B,
        ).move_to(ORIGIN_PT + np.array([0.0, -R - 0.50, 0.0]))

        stage_base = VGroup(
            x_axis,
            y_axis,
            ref_circle,
            pt_0,
            pt_1,
            lbl_1,
            pt_J,
            lbl_J,
            pt_m1,
            lbl_m1,
            stage_label,
        )

        # --------------------------------------------------------
        # 3. Unified Algebraic HUD (Right Panel)
        # --------------------------------------------------------
        HUD_X = 3.55

        # Budget badge
        def make_budget_box(tex_str: str, border_col=BLUE_C) -> VGroup:
            box = RoundedRectangle(
                width=4.6,
                height=0.72,
                corner_radius=0.14,
                fill_color="#161B22",
                fill_opacity=0.95,
                stroke_color=border_col,
                stroke_width=2.0,
            )
            txt = MathTex(tex_str, font_size=32, color=WHITE).move_to(box)
            return VGroup(box, txt).move_to([HUD_X, 1.95, 0])

        # Exact twin constants card
        def make_constants_card(e_tex: str, pi_tex: str, extra_note: str) -> VGroup:
            box = RoundedRectangle(
                width=4.6,
                height=1.95,
                corner_radius=0.14,
                fill_color="#161B22",
                fill_opacity=0.90,
                stroke_color=GRAY_D,
                stroke_width=1.4,
            )
            t_e = MathTex(e_tex, font_size=25, color=TEAL_A)
            t_pi = MathTex(pi_tex, font_size=25, color=BLUE_A)
            t_note = Text(extra_note, font_size=14, color=GRAY_B)
            content = VGroup(t_e, t_pi, t_note).arrange(DOWN, buff=0.18).move_to(box)
            return VGroup(box, content).move_to([HUD_X, 0.35, 0])

        # Rock-solid Invariant Box (NEVER breaks across all B)
        inv_box = RoundedRectangle(
            width=4.6,
            height=1.78,
            corner_radius=0.16,
            fill_color="#0F2417",
            fill_opacity=0.92,
            stroke_color=GREEN_C,
            stroke_width=2.4,
        ).move_to([HUD_X, -1.80, 0])

        inv_eq = MathTex(
            r"\exp_B(0, \tilde{\pi}_B) \oplus \mathbf{1}_B = \mathbf{0}",
            font_size=27,
            color=WHITE,
        ).move_to(inv_box.get_center() + UP * 0.30)

        inv_pill_bg = RoundedRectangle(
            width=3.55,
            height=0.44,
            corner_radius=0.20,
            fill_color=GREEN_E,
            fill_opacity=0.55,
            stroke_color=GREEN_B,
            stroke_width=1.4,
        ).move_to(inv_box.get_center() + DOWN * 0.36)

        inv_pill_txt = Text(
            "EXACT IN ℚ  ·  0 ERROR ✓",
            font_size=15,
            weight=BOLD,
            color=GREEN_A,
        ).move_to(inv_pill_bg)

        invariant_card = VGroup(inv_box, inv_eq, inv_pill_bg, inv_pill_txt)

        # Helper to build the 4B-gon and its upper-half Shoelace fan
        def build_discrete_circle(B: int):
            q1 = [cayley_rotor(k / B) for k in range(B)]
            all_pts = []
            for m in range(4):
                for p in q1:
                    rp = rot_J(p, m)
                    all_pts.append(to_stage(rp[0], rp[1]))

            # Full 4B-gon outline
            outline = Polygon(
                *all_pts,
                stroke_color=BLUE_B,
                stroke_width=2.4 if B <= 5 else 1.9,
                fill_opacity=0,
                z_index=4,
            )

            # Vertices (only show dots when not too dense)
            dots = VGroup()
            if B <= 6:
                for p in all_pts:
                    dots.add(Dot(p, radius=0.042, color=BLUE_A, z_index=5))

            # Upper-half Shoelace triangles (from (1,0) through (0,1) to (-1,0))
            # First B triangles are Q1 (Blue); next B triangles are J(Q1) (Purple/Cyan)
            tris = VGroup()
            for i in range(2 * B):
                p_a = all_pts[i]
                p_b = all_pts[i + 1]
                col = BLUE_C if i < B else PURPLE_C
                tri = Polygon(
                    ORIGIN_PT,
                    p_a,
                    p_b,
                    fill_color=col,
                    fill_opacity=0.34 if (i % 2 == 0) else 0.24,
                    stroke_color=BLUE_A if i < B else PURPLE_A,
                    stroke_width=1.2 if B <= 5 else 0.6,
                    z_index=2,
                )
                tris.add(tri)

            # Upper arc path for rotor sweep
            upper_pts = all_pts[: 2 * B + 1]
            upper_arc = VMobject(stroke_color=GOLD_B, stroke_width=3.2, z_index=6)
            upper_arc.set_points_as_corners(upper_pts)

            return outline, dots, tris, upper_arc, upper_pts

        # --------------------------------------------------------
        # 4. ACT I: B = 1 (The Square Hook — Exactness at B=1!)
        # --------------------------------------------------------
        budget_box = make_budget_box(r"B = 1 \;\; (4\text{-gon})")
        const_card = make_constants_card(
            format_e_tex(1),
            format_pi_tex(1),
            "Just a crude square — yet already exact!",
        )

        self.play(
            FadeIn(stage_base), FadeIn(budget_box), FadeIn(const_card), run_time=0.9
        )

        outline, dots, tris, upper_arc, upper_pts = build_discrete_circle(1)
        self.play(Create(outline), FadeIn(dots), run_time=0.8)

        # Sweep rotor from (1,0) -> (0,1) -> (-1,0) at B = 1
        rotor = Dot(upper_pts[0], radius=0.10, color=GOLD_A, z_index=12)
        self.play(FadeIn(rotor), run_time=0.3)

        # Step 1: Q1 triangle
        self.play(
            rotor.animate.move_to(upper_pts[1]),
            FadeIn(tris[0]),
            Create(Line(upper_pts[0], upper_pts[1], color=GOLD_B, stroke_width=3.2)),
            run_time=0.85,
        )
        # Step 2: J-rotated Q2 triangle -> lands on (-1, 0)
        self.play(
            rotor.animate.move_to(upper_pts[2]),
            FadeIn(tris[1]),
            Create(Line(upper_pts[1], upper_pts[2], color=GOLD_B, stroke_width=3.2)),
            run_time=0.85,
        )

        # Visual cancellation: (-1, 0) + (1, 0) = (0, 0)
        vec_left = Arrow(
            ORIGIN_PT,
            to_stage(-1, 0),
            buff=0.06,
            color=GOLD_C,
            stroke_width=4,
            z_index=9,
        )
        vec_right = Arrow(
            ORIGIN_PT,
            to_stage(1, 0),
            buff=0.06,
            color=TEAL_C,
            stroke_width=4,
            z_index=9,
        )
        flash = Circle(radius=0.18, color=GREEN_B, stroke_width=3).move_to(
            to_stage(-1, 0)
        )

        self.play(
            GrowArrow(vec_left),
            GrowArrow(vec_right),
            Create(flash),
            FadeIn(invariant_card, scale=0.92),
            run_time=0.9,
        )
        self.play(FadeOut(flash), FadeOut(vec_left), FadeOut(vec_right), run_time=0.5)
        self.wait(1.3)

        # Replace the two individual segments with unified upper_arc so morphing is clean
        self.add(upper_arc)
        # Clean up temporary lines from B=1 sweep by grouping current dynamic geometry
        # (re-sync by fading out and keeping outline/dots/tris/upper_arc)
        for m in list(self.mobjects):
            if isinstance(m, Line) and m not in (x_axis, y_axis):
                self.remove(m)

        # --------------------------------------------------------
        # 5. ACT II: B = 2 -> 3 -> 5 -> 12 (Geometry Refines, Structure Locked!)
        # --------------------------------------------------------
        stages = [
            (2, "8 rational Cayley vertices (Q2 = J · Q1)", 1.3),
            (3, "12 rational vertices · 0 irrational roots", 1.1),
            (5, "20 rational vertices · J² = ⊖Id locked", 1.0),
            (12, "48 rational vertices · still 100% in ℚ", 1.2),
        ]

        for B, note, pause in stages:
            new_budget = make_budget_box(rf"B = {B} \;\; ({4 * B}\text{{-gon}})")
            new_const = make_constants_card(format_e_tex(B), format_pi_tex(B), note)
            new_outline, new_dots, new_tris, new_arc, new_pts = build_discrete_circle(B)

            # Reset rotor to start and sweep along the refined polygon
            self.play(
                ReplacementTransform(budget_box, new_budget),
                ReplacementTransform(const_card, new_const),
                ReplacementTransform(outline, new_outline),
                FadeTransform(dots, new_dots),
                FadeTransform(tris, new_tris),
                ReplacementTransform(upper_arc, new_arc),
                MoveAlongPath(rotor, new_arc),
                Indicate(inv_box, color=GREEN_A, scale_factor=1.03),
                run_time=1.35 if B <= 3 else 1.15,
            )

            budget_box, const_card = new_budget, new_const
            outline, dots, tris, upper_arc = new_outline, new_dots, new_tris, new_arc
            self.wait(pause)

        # --------------------------------------------------------
        # 6. ACT III: B -> infinity (Synchronous Completion to C)
        # --------------------------------------------------------
        inf_budget = make_budget_box(r"B \longrightarrow \infty", border_col=GOLD_C)
        inf_const = make_constants_card(
            r"\tilde{e}_B \longrightarrow e",
            r"\tilde{\pi}_B \longrightarrow \pi",
            "Threefold Synchronous Completion to ℂ",
        )

        smooth_circle = Circle(
            radius=R, stroke_color=BLUE_A, stroke_width=2.8, z_index=4
        ).move_to(ORIGIN_PT)
        smooth_sector = Sector(
            radius=R,
            angle=PI,
            start_angle=0,
            arc_center=ORIGIN_PT,
            fill_color=BLUE_C,
            fill_opacity=0.28,
            stroke_width=0,
            z_index=2,
        )
        smooth_arc = Arc(
            radius=R,
            start_angle=0,
            angle=PI,
            arc_center=ORIGIN_PT,
            stroke_color=GOLD_B,
            stroke_width=3.5,
            z_index=6,
        )

        classical_euler = MathTex(
            r"e^{i\pi} + 1 = 0",
            font_size=36,
            color=GOLD_A,
        ).move_to(inv_eq.get_center())

        classical_pill = Text(
            "CLASSICAL LIMIT IN ℂ",
            font_size=15,
            weight=BOLD,
            color=GOLD_A,
        ).move_to(inv_pill_txt.get_center())

        classical_stage_lbl = MathTex(
            r"\mathcal{F}_B \xrightarrow{B \to \infty} (\mathbb{C},\, +,\, \times,\, i)",
            font_size=22,
            color=GOLD_B,
        ).move_to(stage_label.get_center())

        self.play(
            ReplacementTransform(budget_box, inf_budget),
            ReplacementTransform(const_card, inf_const),
            ReplacementTransform(outline, smooth_circle),
            FadeOut(dots),
            FadeTransform(tris, smooth_sector),
            ReplacementTransform(upper_arc, smooth_arc),
            MoveAlongPath(rotor, smooth_arc),
            ReplacementTransform(inv_eq, classical_euler),
            ReplacementTransform(inv_pill_txt, classical_pill),
            inv_box.animate.set_stroke(GOLD_C),
            inv_pill_bg.animate.set_stroke(GOLD_B).set_fill(GOLD_E, opacity=0.45),
            ReplacementTransform(stage_label, classical_stage_lbl),
            run_time=1.8,
        )

        # Final signature banner
        footer = Text(
            "100% Computable & Machine-Verified in Lean 4 (0 sorry · 0 Real in core)",
            font_size=16,
            color=GREEN_B,
        ).to_edge(DOWN, buff=0.22)
        self.play(FadeIn(footer, shift=UP * 0.12), run_time=0.7)
        self.wait(2.5)
