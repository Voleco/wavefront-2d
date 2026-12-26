from fractions import Fraction

import numpy as np
from manim import *

# ============================================================
# Exact Pure-Rational Computation (Matching Lean 4 Core)
# ============================================================


def d_pi(B: int) -> Fraction:
    r"""Exact rational \tilde{\pi}_B = 4 * ShoelaceArea({R_1(k/B)}_{k=0}^B)."""
    total = Fraction(0, 1)
    for k in range(B):
        num = B * (B * B + k * (k + 1))
        den = (B * B + k * k) * (B * B + (k + 1) * (k + 1))
        total += Fraction(num, den)
    return 4 * total


def d_e(B: int) -> Fraction:
    r"""Exact rational \tilde{e}_B = (1 + 1/B)^B."""
    return Fraction(B + 1, B) ** B


def cayley_rotor(tau: float) -> np.ndarray:
    """Rational Cayley rotor R_1(tau) on the unit circle."""
    denom = 1.0 + tau * tau
    return np.array([(1.0 - tau * tau) / denom, (2.0 * tau) / denom])


def rot_J_2d(pt: np.ndarray, times: int = 1) -> np.ndarray:
    """Symplectic involution J(U, V) = (-V, U)."""
    u, v = pt[0], pt[1]
    for _ in range(times % 4):
        u, v = -v, u
    return np.array([u, v])


def discrete_circle_uv(B: int) -> list[np.ndarray]:
    """Return the 4B vertices of the discrete unit circle in (U, V) space."""
    q1 = [cayley_rotor(k / B) for k in range(B)]
    pts = []
    for m in range(4):
        for p in q1:
            pts.append(rot_J_2d(p, m))
    return pts


def sample_uv_polyline(
    uv_pts: list[np.ndarray], samples_per_seg: int = 10, closed: bool = False
) -> list[np.ndarray]:
    """Uniformly sample points along a polyline in (U, V) space so L/R animations stay 100% in sync."""
    out = []
    n = len(uv_pts)
    seg_count = n if closed else n - 1
    for i in range(seg_count):
        p0 = uv_pts[i]
        p1 = uv_pts[(i + 1) % n]
        for s in range(samples_per_seg):
            t = s / samples_per_seg
            out.append((1.0 - t) * p0 + t * p1)
    out.append(uv_pts[0] if closed else uv_pts[-1])
    return out


# ============================================================
# Video 2 MVP: Real (x, w) Hyperbolic Orbit  --DLog_B-->  Readout Rotation
# ============================================================


class EulerRotationDualScene(Scene):
    def construct(self):
        self.camera.background_color = "#0D1117"

        # --------------------------------------------------------
        # 1. Header
        # --------------------------------------------------------
        title = Tex(
            r"\textbf{What Does ``Rotating $e$ by $i\pi$'' Actually Do in $\mathbb{Q}_{>0}^2$?}",
            font_size=34,
            color=WHITE,
        ).to_edge(UP, buff=0.22)

        subtitle = Tex(
            r"Not an arbitrary circle --- a native hyperbolic orbit in $(x, w)$ straightened by $\mathbf{DLog}_B$",
            font_size=22,
            color=GRAY_B,
        ).next_to(title, DOWN, buff=0.08)

        self.play(FadeIn(title, shift=DOWN * 0.15), FadeIn(subtitle), run_time=0.8)

        # --------------------------------------------------------
        # 2. Left Panel: Original First Quadrant (x, w) in Q_{>0}^2
        # --------------------------------------------------------
        VIEW_MAX = 4.35
        left_axes = Axes(
            x_range=[0, VIEW_MAX, 1],
            y_range=[0, VIEW_MAX, 1],
            x_length=4.45,
            y_length=4.45,
            axis_config={
                "include_numbers": True,
                "font_size": 17,
                "color": GRAY_B,
                "stroke_width": 1.5,
                "tip_length": 0.16,
            },
        ).move_to([-3.65, -0.35, 0])

        lx_lbl = MathTex(r"x", font_size=25, color=GRAY_A).next_to(
            left_axes.x_axis.get_end(), RIGHT, buff=0.08
        )
        lw_lbl = MathTex(r"w", font_size=25, color=GRAY_A).next_to(
            left_axes.y_axis.get_end(), UP, buff=0.06
        )
        left_hdr = Tex(
            r"\textbf{Original State Space} $(x, w) \in \mathbb{Q}_{>0}^2$",
            font_size=24,
            color=TEAL_B,
        ).next_to(left_axes, UP, buff=0.30)

        # Background reference curves in (x, w): Equator xw = 1 and Ray x = w
        eq_hyperbola = DashedVMobject(
            left_axes.plot(
                lambda x: 1.0 / x,
                x_range=[1.0 / (VIEW_MAX - 0.15), VIEW_MAX - 0.15],
                color=GOLD_C,
                stroke_width=1.6,
                stroke_opacity=0.60,
            ),
            num_dashes=34,
        )
        eq_lbl = MathTex(r"xw=1", font_size=18, color=GOLD_B).move_to(
            left_axes.c2p(3.55, 0.56)
        )

        diag_ray = DashedLine(
            left_axes.c2p(0.15, 0.15),
            left_axes.c2p(VIEW_MAX - 0.18, VIEW_MAX - 0.18),
            color=TEAL_C,
            stroke_width=1.4,
            stroke_opacity=0.50,
        )
        ray_lbl = MathTex(r"x=w", font_size=18, color=TEAL_B).move_to(
            left_axes.c2p(3.65, 4.02)
        )

        # Multiplicative origin (1, 1)
        origin_L_dot = Dot(
            left_axes.c2p(1.0, 1.0), radius=0.065, color=WHITE, z_index=10
        )
        origin_L_lbl = MathTex(r"(1,1)", font_size=18, color=WHITE).next_to(
            origin_L_dot, UL, buff=0.06
        )

        left_static = VGroup(
            left_axes,
            lx_lbl,
            lw_lbl,
            left_hdr,
            eq_hyperbola,
            eq_lbl,
            diag_ray,
            ray_lbl,
            origin_L_dot,
            origin_L_lbl,
        )

        # --------------------------------------------------------
        # 3. Right Panel: Readout Plane F_B = Q[X]/(X^2 + 1)
        # --------------------------------------------------------
        R_CENTER = np.array([3.65, -0.35, 0.0])
        R_RAD = 1.92

        def to_right(u: float, v: float) -> np.ndarray:
            return R_CENTER + R_RAD * np.array([u, v, 0.0])

        rx_axis = Line(
            to_right(-1.25, 0), to_right(1.25, 0), stroke_color=GRAY_D, stroke_width=1.5
        )
        ry_axis = Line(
            to_right(0, -1.25), to_right(0, 1.25), stroke_color=GRAY_D, stroke_width=1.5
        )
        ru_lbl = MathTex(r"U", font_size=22, color=GRAY_B).next_to(
            rx_axis.get_end(), RIGHT, buff=0.08
        )
        rv_lbl = MathTex(r"V", font_size=22, color=GRAY_B).next_to(
            ry_axis.get_end(), UP, buff=0.06
        )

        right_hdr = Tex(
            r"\textbf{Readout Plane} $\mathcal{F}_B \cong \mathbb{Q}[X]/(X^2 + 1)$",
            font_size=24,
            color=BLUE_B,
        ).move_to([R_CENTER[0], left_hdr.get_y(), 0])

        ref_circle_R = DashedVMobject(
            Circle(
                radius=R_RAD, stroke_color=GRAY_C, stroke_width=1.2, stroke_opacity=0.35
            ).move_to(R_CENTER),
            num_dashes=40,
        )

        origin_R_dot = Dot(R_CENTER, radius=0.055, color=WHITE, z_index=10)
        lbl_R_1 = MathTex(r"(1,0)", font_size=18, color=TEAL_A).next_to(
            to_right(1, 0), DR, buff=0.06
        )
        lbl_R_J = MathTex(r"(0,1)", font_size=18, color=PURPLE_A).next_to(
            to_right(0, 1), UR, buff=0.06
        )
        lbl_R_m1 = MathTex(r"(-1,0)", font_size=18, color=GOLD_A).next_to(
            to_right(-1, 0), DL, buff=0.06
        )

        right_static = VGroup(
            rx_axis,
            ry_axis,
            ru_lbl,
            rv_lbl,
            right_hdr,
            ref_circle_R,
            origin_R_dot,
            lbl_R_1,
            lbl_R_J,
            lbl_R_m1,
        )

        # --------------------------------------------------------
        # 4. Center Bridge: DLog_B + Budget Badge
        # --------------------------------------------------------
        bridge_arrow = Arrow(
            [-0.90, -0.35, 0],
            [0.90, -0.35, 0],
            color=BLUE_B,
            stroke_width=2.8,
            max_tip_length_to_length_ratio=0.16,
        )
        bridge_lbl = MathTex(r"\mathbf{DLog}_B", font_size=24, color=BLUE_A).next_to(
            bridge_arrow, UP, buff=0.08
        )
        bridge_sub = MathTex(
            r"\big(\tfrac{1}{2}\mathrm{DLog}_B(xw),\,\tfrac{1}{2}\mathrm{DLog}_B(\tfrac{x}{w})\big)",
            font_size=14,
            color=GRAY_B,
        ).next_to(bridge_arrow, DOWN, buff=0.10)

        def make_budget_badge(tex_str: str, border_col=BLUE_C) -> VGroup:
            bg = RoundedRectangle(
                width=2.4,
                height=0.52,
                corner_radius=0.12,
                fill_color="#161B22",
                fill_opacity=0.95,
                stroke_color=border_col,
                stroke_width=2.0,
            )
            txt = MathTex(tex_str, font_size=26, color=WHITE).move_to(bg)
            return VGroup(bg, txt).move_to([0.0, 1.35, 0])

        self.play(
            FadeIn(left_static),
            FadeIn(right_static),
            FadeIn(bridge_arrow),
            FadeIn(bridge_lbl),
            FadeIn(bridge_sub),
            run_time=1.0,
        )

        # --------------------------------------------------------
        # Helper: Build Synchronized Left (x,w) & Right (U,V) Geometry
        # --------------------------------------------------------
        def build_dual_stage(B: int | None):
            """
            If B is int: build exact discrete 4B-gon in (U, V) and its pullback orbit in (x, w).
            If B is None: build smooth classical B -> inf limit.
            """
            if B is not None:
                e_val = float(d_e(B))
                uv_verts = discrete_circle_uv(B)
                # Full closed loop samples
                sps = 14 if B <= 2 else (8 if B <= 4 else 4)
                full_uv = sample_uv_polyline(uv_verts, samples_per_seg=sps, closed=True)
                # Upper half-turn samples: from (1,0) through (0,1) to (-1,0)
                upper_verts = uv_verts[: 2 * B + 1]
                upper_uv = sample_uv_polyline(
                    upper_verts, samples_per_seg=sps, closed=False
                )
                # Split upper half into Q1 and Q2 for clear J-action
                q1_uv = sample_uv_polyline(
                    uv_verts[: B + 1], samples_per_seg=sps, closed=False
                )
                q2_uv = sample_uv_polyline(
                    uv_verts[B : 2 * B + 1], samples_per_seg=sps, closed=False
                )
            else:
                e_val = float(np.e)
                thetas_full = np.linspace(0, TAU, 160)
                full_uv = [np.array([np.cos(t), np.sin(t)]) for t in thetas_full]
                thetas_up = np.linspace(0, PI, 80)
                upper_uv = [np.array([np.cos(t), np.sin(t)]) for t in thetas_up]
                q1_uv = upper_uv[:41]
                q2_uv = upper_uv[40:]

            def uv_to_left_pt(uv: np.ndarray) -> np.ndarray:
                x = e_val ** (uv[0] + uv[1])
                w = e_val ** (uv[0] - uv[1])
                return left_axes.c2p(x, w)

            # Left full orbit (dimmer outline)
            left_full = VMobject(
                stroke_color=BLUE_B, stroke_width=2.0, stroke_opacity=0.50, z_index=3
            )
            left_full.set_points_as_corners([uv_to_left_pt(p) for p in full_uv])

            # Left upper half-turn path (bright gold)
            left_upper = VMobject(stroke_color=GOLD_B, stroke_width=3.6, z_index=6)
            left_upper.set_points_as_corners([uv_to_left_pt(p) for p in upper_uv])

            left_q1 = VMobject(stroke_color=BLUE_A, stroke_width=3.6, z_index=6)
            left_q1.set_points_as_corners([uv_to_left_pt(p) for p in q1_uv])

            left_q2 = VMobject(stroke_color=PURPLE_A, stroke_width=3.6, z_index=6)
            left_q2.set_points_as_corners([uv_to_left_pt(p) for p in q2_uv])

            # Right full outline
            right_full = VMobject(
                stroke_color=BLUE_B, stroke_width=2.0, stroke_opacity=0.65, z_index=3
            )
            right_full.set_points_as_corners([to_right(p[0], p[1]) for p in full_uv])

            # Right upper half-turn path (bright gold)
            right_upper = VMobject(stroke_color=GOLD_B, stroke_width=3.4, z_index=6)
            right_upper.set_points_as_corners([to_right(p[0], p[1]) for p in upper_uv])

            right_q1 = VMobject(stroke_color=BLUE_A, stroke_width=3.4, z_index=6)
            right_q1.set_points_as_corners([to_right(p[0], p[1]) for p in q1_uv])

            right_q2 = VMobject(stroke_color=PURPLE_A, stroke_width=3.4, z_index=6)
            right_q2.set_points_as_corners([to_right(p[0], p[1]) for p in q2_uv])

            # Right Shoelace fan (Q1 Blue, Q2 Purple)
            right_fan = VGroup()
            if B is not None:
                for i in range(2 * B):
                    p_a = to_right(uv_verts[i][0], uv_verts[i][1])
                    p_b = to_right(uv_verts[i + 1][0], uv_verts[i + 1][1])
                    col = BLUE_C if i < B else PURPLE_C
                    right_fan.add(
                        Polygon(
                            R_CENTER,
                            p_a,
                            p_b,
                            fill_color=col,
                            fill_opacity=0.32 if i % 2 == 0 else 0.22,
                            stroke_color=BLUE_A if i < B else PURPLE_A,
                            stroke_width=1.1 if B <= 4 else 0.6,
                            z_index=2,
                        )
                    )
            else:
                right_fan.add(
                    Sector(
                        radius=R_RAD,
                        angle=PI / 2,
                        start_angle=0,
                        arc_center=R_CENTER,
                        fill_color=BLUE_C,
                        fill_opacity=0.28,
                        stroke_width=0,
                        z_index=2,
                    ),
                    Sector(
                        radius=R_RAD,
                        angle=PI / 2,
                        start_angle=PI / 2,
                        arc_center=R_CENTER,
                        fill_color=PURPLE_C,
                        fill_opacity=0.28,
                        stroke_width=0,
                        z_index=2,
                    ),
                )

            # Three exact rational anchor dots on Left: (e_B, e_B), (e_B, 1/e_B), (1/e_B, 1/e_B)
            pL_1 = left_axes.c2p(e_val, e_val)
            pL_J = left_axes.c2p(e_val, 1.0 / e_val)
            pL_m1 = left_axes.c2p(1.0 / e_val, 1.0 / e_val)

            dotL_1 = Dot(pL_1, radius=0.075, color=TEAL_C, z_index=9)
            dotL_J = Dot(pL_J, radius=0.075, color=PURPLE_B, z_index=9)
            dotL_m1 = Dot(pL_m1, radius=0.075, color=GOLD_C, z_index=9)

            if B == 1:
                lblL_1 = MathTex(r"(2, 2)", font_size=19, color=TEAL_A).next_to(
                    dotL_1, UR, buff=0.06
                )
                lblL_J = MathTex(
                    r"(2, \tfrac{1}{2})", font_size=19, color=PURPLE_A
                ).next_to(dotL_J, DR, buff=0.06)
                lblL_m1 = MathTex(
                    r"(\tfrac{1}{2}, \tfrac{1}{2})", font_size=19, color=GOLD_A
                ).next_to(dotL_m1, DL, buff=0.06)
            elif B is not None:
                lblL_1 = MathTex(
                    rf"(\tilde{{e}}_{{{B}}}, \tilde{{e}}_{{{B}}})",
                    font_size=18,
                    color=TEAL_A,
                ).next_to(dotL_1, UR, buff=0.06)
                lblL_J = MathTex(
                    rf"(\tilde{{e}}_{{{B}}}, \tilde{{e}}_{{{B}}}^{{-1}})",
                    font_size=18,
                    color=PURPLE_A,
                ).next_to(dotL_J, DR, buff=0.06)
                lblL_m1 = MathTex(
                    rf"(\tilde{{e}}_{{{B}}}^{{-1}}, \tilde{{e}}_{{{B}}}^{{-1}})",
                    font_size=18,
                    color=GOLD_A,
                ).next_to(dotL_m1, DL, buff=0.06)
            else:
                lblL_1 = MathTex(r"(e, e)", font_size=19, color=TEAL_A).next_to(
                    dotL_1, UR, buff=0.06
                )
                lblL_J = MathTex(r"(e, e^{-1})", font_size=19, color=PURPLE_A).next_to(
                    dotL_J, DR, buff=0.06
                )
                lblL_m1 = MathTex(
                    r"(e^{-1}, e^{-1})", font_size=19, color=GOLD_A
                ).next_to(dotL_m1, DL, buff=0.06)

            anchors_L = VGroup(dotL_1, dotL_J, dotL_m1, lblL_1, lblL_J, lblL_m1)

            return {
                "left_full": left_full,
                "left_upper": left_upper,
                "left_q1": left_q1,
                "left_q2": left_q2,
                "right_full": right_full,
                "right_upper": right_upper,
                "right_q1": right_q1,
                "right_q2": right_q2,
                "right_fan": right_fan,
                "anchors_L": anchors_L,
                "pL_1": pL_1,
                "pL_J": pL_J,
                "pL_m1": pL_m1,
            }

        # --------------------------------------------------------
        # 5. ACT I: B = 1 — The Square in F_1 IS a Rational Rectangle in (x, w)!
        # --------------------------------------------------------
        badge = make_budget_badge(r"B = 1")
        st1 = build_dual_stage(1)

        cap = Tex(
            r"\textbf{$B = 1$ ($\tilde{e}_1 = 2,\, \tilde{\pi}_1 = 2$): Start at $(2, 2)$ on $x = w \;\Longleftrightarrow\; (1, 0)$ in readout plane}",
            font_size=21,
            color=TEAL_A,
        ).to_edge(DOWN, buff=0.22)

        rotor_L = Dot(st1["pL_1"], radius=0.105, color=GOLD_A, z_index=15)
        rotor_R = Dot(to_right(1, 0), radius=0.105, color=GOLD_A, z_index=15)

        self.play(
            FadeIn(badge),
            Create(st1["left_full"]),
            Create(st1["right_full"]),
            FadeIn(st1["anchors_L"][0]),
            FadeIn(st1["anchors_L"][3]),
            FadeIn(rotor_L),
            FadeIn(rotor_R),
            FadeIn(cap),
            run_time=1.0,
        )
        self.wait(0.8)

        # Step 1: Quarter-turn (J): (2,2) -> (2, 1/2) on xw = 1
        cap_q1 = Tex(
            r"\textbf{Quarter-turn $J$: $(2, 2)$ drops straight onto the hyperbola $xw = 1$ at $(2, \tfrac{1}{2})$}",
            font_size=21,
            color=BLUE_A,
        ).to_edge(DOWN, buff=0.22)

        self.play(
            MoveAlongPath(rotor_L, st1["left_q1"]),
            MoveAlongPath(rotor_R, st1["right_q1"]),
            Create(st1["left_q1"]),
            Create(st1["right_q1"]),
            FadeIn(st1["right_fan"][0]),
            FadeIn(st1["anchors_L"][1]),
            FadeIn(st1["anchors_L"][4]),
            ReplacementTransform(cap, cap_q1),
            run_time=1.25,
        )
        cap = cap_q1
        self.wait(0.7)

        # Step 2: Second quarter-turn (J^2): (2, 1/2) -> (1/2, 1/2)
        cap_q2 = Tex(
            r"\textbf{Half-turn $J^2$ (area $= \tilde{\pi}_1/2$): slides horizontally to the exact reciprocal $(\tfrac{1}{2}, \tfrac{1}{2})$!}",
            font_size=21,
            color=PURPLE_A,
        ).to_edge(DOWN, buff=0.22)

        self.play(
            MoveAlongPath(rotor_L, st1["left_q2"]),
            MoveAlongPath(rotor_R, st1["right_q2"]),
            Create(st1["left_q2"]),
            Create(st1["right_q2"]),
            FadeIn(st1["right_fan"][1]),
            FadeIn(st1["anchors_L"][2]),
            FadeIn(st1["anchors_L"][5]),
            ReplacementTransform(cap, cap_q2),
            run_time=1.25,
        )
        cap = cap_q2
        self.wait(0.8)

        # Visual Multiplicative Cancellation in (x, w) <-> Additive Cancellation in (U, V)
        c_L1 = Dot(st1["pL_1"], radius=0.09, color=TEAL_B, z_index=16)
        c_Lm1 = Dot(st1["pL_m1"], radius=0.09, color=GOLD_B, z_index=16)
        c_R1 = Dot(to_right(1, 0), radius=0.09, color=TEAL_B, z_index=16)
        c_Rm1 = Dot(to_right(-1, 0), radius=0.09, color=GOLD_B, z_index=16)

        cap_cancel = MathTex(
            r"(\tfrac{1}{2}, \tfrac{1}{2}) \oplus (2, 2) = (1, 1) \quad\Longleftrightarrow\quad \exp_1(0, \tilde{\pi}_1) \oplus \mathbf{1}_1 = \mathbf{0} \;\;\; [\text{EXACT IN }\mathbb{Q}\;\checkmark]",
            font_size=21,
            color=GREEN_A,
        ).to_edge(DOWN, buff=0.20)

        self.play(
            c_L1.animate.move_to(left_axes.c2p(1, 1)),
            c_Lm1.animate.move_to(left_axes.c2p(1, 1)),
            c_R1.animate.move_to(R_CENTER),
            c_Rm1.animate.move_to(R_CENTER),
            ReplacementTransform(cap, cap_cancel),
            run_time=1.15,
        )
        flash_L = Circle(radius=0.18, color=GREEN_B, stroke_width=3).move_to(
            left_axes.c2p(1, 1)
        )
        flash_R = Circle(radius=0.18, color=GREEN_B, stroke_width=3).move_to(R_CENTER)
        self.play(
            Create(flash_L),
            Create(flash_R),
            FadeOut(c_L1),
            FadeOut(c_Lm1),
            FadeOut(c_R1),
            FadeOut(c_Rm1),
            run_time=0.45,
        )
        self.play(FadeOut(flash_L), FadeOut(flash_R), run_time=0.35)
        cap = cap_cancel
        self.wait(1.0)

        # Unify q1+q2 into left_upper / right_upper for clean morphing
        cur_left_full = st1["left_full"]
        cur_left_upper = st1["left_upper"]
        cur_right_full = st1["right_full"]
        cur_right_upper = st1["right_upper"]
        cur_right_fan = st1["right_fan"]
        cur_anchors_L = st1["anchors_L"]

        self.add(cur_left_upper, cur_right_upper)
        self.remove(st1["left_q1"], st1["left_q2"], st1["right_q1"], st1["right_q2"])

        # --------------------------------------------------------
        # 6. ACT II: B = 2 -> 4 -> 12 — Rectangle Warps into Hyperbolic Loop!
        # --------------------------------------------------------
        evolutions = [
            (
                2,
                r"B = 2",
                r"$B = 2$ ($\tilde{e}_2 = \tfrac{9}{4},\, \tilde{\pi}_2 = \tfrac{14}{5}$): Rectangle bows into an $8$-vertex hyperbolic loop",
                1.1,
            ),
            (
                4,
                r"B = 4",
                r"$B = 4$ ($16$-gon): Every finite $B$ stays $100\%$ exact on $xw = 1$ and $x = w$",
                1.0,
            ),
            (
                12,
                r"B = 12",
                r"$B = 12$ ($48$-gon): Curved non-Euclidean orbit in $(x, w) \;\Longleftrightarrow\;$ clean rotation in $\mathcal{F}_B$",
                1.2,
            ),
        ]

        for B, b_tex, note, pause in evolutions:
            st = build_dual_stage(B)
            new_badge = make_budget_badge(b_tex)
            new_cap = Tex(note, font_size=21, color=GRAY_A).to_edge(DOWN, buff=0.22)

            self.play(
                ReplacementTransform(badge, new_badge),
                ReplacementTransform(cur_left_full, st["left_full"]),
                ReplacementTransform(cur_left_upper, st["left_upper"]),
                ReplacementTransform(cur_right_full, st["right_full"]),
                ReplacementTransform(cur_right_upper, st["right_upper"]),
                FadeTransform(cur_right_fan, st["right_fan"]),
                ReplacementTransform(cur_anchors_L, st["anchors_L"]),
                MoveAlongPath(rotor_L, st["left_upper"]),
                MoveAlongPath(rotor_R, st["right_upper"]),
                ReplacementTransform(cap, new_cap),
                run_time=1.55,
            )

            badge = new_badge
            cap = new_cap
            cur_left_full = st["left_full"]
            cur_left_upper = st["left_upper"]
            cur_right_full = st["right_full"]
            cur_right_upper = st["right_upper"]
            cur_right_fan = st["right_fan"]
            cur_anchors_L = st["anchors_L"]
            self.wait(pause)

        # --------------------------------------------------------
        # 7. ACT III: B -> infinity — Classical Limit e^{i pi} + 1 = 0
        # --------------------------------------------------------
        st_inf = build_dual_stage(None)
        inf_badge = make_budget_badge(r"B \to \infty", border_col=GOLD_C)
        inf_cap = MathTex(
            r"(e^{-1}, e^{-1}) \oplus (e, e) = (1, 1) \quad\xrightarrow{\;\mathbf{DLog}_\infty\;}\quad e^{i\pi} + 1 = 0",
            font_size=24,
            color=GOLD_A,
        ).to_edge(DOWN, buff=0.20)

        self.play(
            ReplacementTransform(badge, inf_badge),
            ReplacementTransform(cur_left_full, st_inf["left_full"]),
            ReplacementTransform(cur_left_upper, st_inf["left_upper"]),
            ReplacementTransform(cur_right_full, st_inf["right_full"]),
            ReplacementTransform(cur_right_upper, st_inf["right_upper"]),
            FadeTransform(cur_right_fan, st_inf["right_fan"]),
            ReplacementTransform(cur_anchors_L, st_inf["anchors_L"]),
            MoveAlongPath(rotor_L, st_inf["left_upper"]),
            MoveAlongPath(rotor_R, st_inf["right_upper"]),
            ReplacementTransform(cap, inf_cap),
            run_time=1.8,
        )
        self.wait(2.5)
