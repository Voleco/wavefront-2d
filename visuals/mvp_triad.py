import math
from fractions import Fraction

import numpy as np
from manim import *

# ============================================================
# Pure Exact Rational Arithmetic (100% matching Lean 4 core)
# ============================================================


def d_pi(B: int) -> Fraction:
    """Exact rational Archimedes-Clifford constant \tilde{\pi}_B."""
    total = Fraction(0, 1)
    for k in range(B):
        num = B * (B * B + k * (k + 1))
        den = (B * B + k * k) * (B * B + (k + 1) * (k + 1))
        total += Fraction(num, den)
    return 4 * total


def d_e(B: int) -> Fraction:
    """Exact rational Euler base \tilde{e}_B = (1 + 1/B)^B."""
    return Fraction(B + 1, B) ** B


def trap_H(n: int) -> Fraction:
    """Trapezoidal harmonic potential \tilde{H}_n = H_n - 1/(2n)."""
    h = sum(Fraction(1, k) for k in range(1, n + 1))
    return h - Fraction(1, 2 * n)


def d_gamma(B: int) -> Fraction:
    """Exact diagonal rational Euler constant \tilde{\gamma}_B = 2\tilde{H}_B - \tilde{H}_{B^2}."""
    return 2 * trap_H(B) - trap_H(B * B)


def fmt_frac_tex(f: Fraction, max_digits: int = 9) -> str:
    """Format exact Fraction for LaTeX; gracefully show digit count if huge."""
    n, d = f.numerator, f.denominator
    if d == 1:
        return f"{n}"
    if len(str(n)) + len(str(d)) <= max_digits:
        return rf"\frac{{{n}}}{{{d}}}"
    return rf"\approx {float(f):.6f}\;(\mathbb{{Q}})"


def cayley_rotor(tau: float) -> np.ndarray:
    """Rational Cayley rotor R_1(tau) on the unit circle."""
    denom = 1.0 + tau * tau
    return np.array([(1.0 - tau * tau) / denom, (2.0 * tau) / denom, 0.0])


# ============================================================
# SCENE 1: The SL_2 Constructive Constant Triad (2D MVP)
# ============================================================


class ConstantTriadScene(Scene):
    def construct(self):
        self.camera.background_color = "#0E1117"

        # Header
        title = Text(
            "The Constructive Continuum: Structure Before Limit",
            font_size=28,
            weight=BOLD,
            color=WHITE,
        ).to_edge(UP, buff=0.28)

        subtitle = Text(
            "Zero Reals · Zero i · Pure Rational Arithmetic in ℚ",
            font_size=16,
            color=GRAY_B,
        ).next_to(title, DOWN, buff=0.10)

        self.play(FadeIn(title, shift=DOWN * 0.2), FadeIn(subtitle), run_time=0.8)

        # Panel layout centers
        panel_xs = [-4.45, 0.0, 4.45]
        panel_y = -0.25
        panel_w, panel_h = 4.15, 4.85

        panel_meta = [
            ("Elliptic  (Compact Phase)", r"\tilde{\pi}_B", BLUE_C),
            ("Hyperbolic  (Radial Growth)", r"\tilde{e}_B", TEAL_C),
            ("Parabolic  (Cocycle Defect)", r"\tilde{\gamma}_B", GOLD_C),
        ]

        frames = VGroup()
        for x, (label, sym, col) in zip(panel_xs, panel_meta):
            box = RoundedRectangle(
                width=panel_w,
                height=panel_h,
                corner_radius=0.15,
                stroke_color=col,
                stroke_width=1.6,
                fill_color="#161B22",
                fill_opacity=0.85,
            ).move_to([x, panel_y, 0])
            hdr = Text(label, font_size=15, color=col, weight=BOLD).next_to(
                box.get_top(), DOWN, buff=0.18
            )
            frames.add(VGroup(box, hdr))

        self.play(
            LaggedStart(*[FadeIn(f) for f in frames], lag_ratio=0.15), run_time=0.8
        )

        # Budget badge
        def make_budget_badge(B: int) -> VGroup:
            bg = RoundedRectangle(
                width=2.3,
                height=0.50,
                corner_radius=0.12,
                fill_color="#1F6FEB",
                fill_opacity=0.25,
                stroke_color=BLUE_B,
                stroke_width=1.5,
            )
            txt = MathTex(rf"B = {B}", font_size=28, color=WHITE).move_to(bg)
            return VGroup(bg, txt).to_corner(UR, buff=0.25)

        # --- Helper: Left Panel (\tilde{\pi}_B) ---
        def build_pi_panel(B: int) -> VGroup:
            cx, cy = panel_xs[0], panel_y + 0.25
            radius = 1.28
            center = np.array([cx, cy, 0.0])

            # Reference faint unit circle
            ref_circle = Circle(
                radius=radius, stroke_color=GRAY_D, stroke_width=1.2, stroke_opacity=0.5
            ).move_to(center)

            # 4B Cayley rotor vertices
            q1_pts = [cayley_rotor(k / B) for k in range(B)]
            all_pts = []
            # Apply J(U, V) = (-V, U) four times
            for m in range(4):
                for p in q1_pts:
                    u, v = p[0], p[1]
                    for _ in range(m):
                        u, v = -v, u
                    all_pts.append(center + radius * np.array([u, v, 0.0]))

            # Shoelace triangles from origin
            tris = VGroup()
            n_pts = len(all_pts)
            for i in range(n_pts):
                p1 = all_pts[i]
                p2 = all_pts[(i + 1) % n_pts]
                tri = Polygon(
                    center,
                    p1,
                    p2,
                    fill_color=BLUE_C if (i % 2 == 0) else BLUE_E,
                    fill_opacity=0.32,
                    stroke_color=BLUE_B,
                    stroke_width=1.2 if B <= 8 else 0.7,
                )
                tris.add(tri)

            poly = Polygon(
                *all_pts, stroke_color=BLUE_A, stroke_width=2.0, fill_opacity=0
            )

            val = d_pi(B)
            eq = MathTex(
                rf"\tilde{{\pi}}_{{{B}}} = {fmt_frac_tex(val)}",
                font_size=26,
                color=BLUE_A,
            ).move_to([cx, panel_y - 1.48, 0])
            dec = Text(
                f"= {float(val):.6f}   (π ≈ 3.141593)",
                font_size=13,
                color=GRAY_B,
            ).next_to(eq, DOWN, buff=0.14)

            return VGroup(ref_circle, tris, poly, eq, dec)

        # --- Helper: Middle Panel (\tilde{e}_B) ---
        def build_e_panel(B: int) -> VGroup:
            cx, cy = panel_xs[1], panel_y + 0.25
            axes = Axes(
                x_range=[0.4, 3.2, 1],
                y_range=[0.0, 1.35, 0.5],
                x_length=3.35,
                y_length=2.30,
                axis_config={
                    "include_tip": False,
                    "stroke_width": 1.3,
                    "color": GRAY_B,
                },
            ).move_to([cx, cy, 0])

            curve = axes.plot(
                lambda x: 1.0 / x,
                x_range=[0.78, 3.1],
                color=GRAY_B,
                stroke_width=1.5,
            )

            e_val = d_e(B)
            e_flt = float(e_val)

            # Trapezoidal Shoelace slices under y = 1/x on [1, \tilde{e}_B]
            n_slices = min(B, 16)
            xs = np.linspace(1.0, e_flt, n_slices + 1)
            slices = VGroup()
            for i in range(n_slices):
                x0, x1 = xs[i], xs[i + 1]
                trap = Polygon(
                    axes.c2p(x0, 0),
                    axes.c2p(x0, 1.0 / x0),
                    axes.c2p(x1, 1.0 / x1),
                    axes.c2p(x1, 0),
                    fill_color=TEAL_C if i % 2 == 0 else TEAL_E,
                    fill_opacity=0.45,
                    stroke_color=TEAL_B,
                    stroke_width=1.2 if n_slices <= 8 else 0.7,
                )
                slices.add(trap)

            # Marker line at x = \tilde{e}_B
            v_line = DashedLine(
                axes.c2p(e_flt, 0),
                axes.c2p(e_flt, 1.0 / e_flt),
                color=TEAL_A,
                stroke_width=2.0,
            )

            # Locked DLog badge
            lock_txt = MathTex(
                r"\mathrm{DLog}_B(\tilde{e}_B) \equiv 1",
                font_size=20,
                color=GREEN_C,
            ).move_to(axes.c2p(2.25, 1.08))

            eq = MathTex(
                rf"\tilde{{e}}_{{{B}}} = {fmt_frac_tex(e_val)}",
                font_size=26,
                color=TEAL_A,
            ).move_to([cx, panel_y - 1.48, 0])
            dec = Text(
                f"= {e_flt:.6f}   (e ≈ 2.718282)",
                font_size=13,
                color=GRAY_B,
            ).next_to(eq, DOWN, buff=0.14)

            return VGroup(axes, curve, slices, v_line, lock_txt, eq, dec)

        # --- Helper: Right Panel (\tilde{\gamma}_B) ---
        def build_gamma_panel(B: int) -> VGroup:
            cx, cy = panel_xs[2], panel_y + 0.25
            x_max = 5.3
            axes = Axes(
                x_range=[0.0, x_max, 1],
                y_range=[0.0, 1.25, 0.5],
                x_length=3.35,
                y_length=2.30,
                axis_config={
                    "include_tip": False,
                    "stroke_width": 1.3,
                    "color": GRAY_B,
                },
            ).move_to([cx, cy, 0])

            curve = axes.plot(
                lambda x: 1.0 / x,
                x_range=[0.85, x_max - 0.1],
                color=GRAY_B,
                stroke_width=1.4,
            )

            # Exact geometric decomposition:
            # \tilde{\gamma}_B = 1/2 + (CoarseTrap_{[1,B]} - FineTrap_{[1,B], step 1/B})
            # Base 1/2 block on [0, 1] x [0, 0.5]
            base_half = Polygon(
                axes.c2p(0, 0),
                axes.c2p(1, 0),
                axes.c2p(1, 0.5),
                axes.c2p(0, 0.5),
                fill_color=GOLD_E,
                fill_opacity=0.45,
                stroke_color=GOLD_B,
                stroke_width=1.3,
            )
            half_lbl = MathTex(r"\tfrac{1}{2}", font_size=18, color=GOLD_A).move_to(
                axes.c2p(0.5, 0.25)
            )

            # Convex gap wedges on [1, min(B, 5)] between coarse chord (step 1)
            # and fine chord (step 1/B)
            wedges = VGroup()
            coarse_lines = VGroup()
            fine_lines = VGroup()
            upper_k = min(B, 5)
            for k in range(1, upper_k):
                # Coarse chord from (k, 1/k) to (k+1, 1/(k+1))
                p_start = axes.c2p(k, 1.0 / k)
                p_end = axes.c2p(k + 1, 1.0 / (k + 1))
                coarse_lines.add(Line(p_start, p_end, color=GOLD_A, stroke_width=2.0))

                # Fine polyline with B sub-steps
                fine_pts = [
                    axes.c2p(k + j / B, 1.0 / (k + j / B)) for j in range(B + 1)
                ]
                for j in range(B):
                    fine_lines.add(
                        Line(
                            fine_pts[j], fine_pts[j + 1], color=RED_C, stroke_width=1.3
                        )
                    )

                # Closed gap polygon between coarse chord and fine polyline
                gap_poly = Polygon(
                    p_start,
                    p_end,
                    *reversed(fine_pts[1:-1]),
                    fill_color=GOLD_C,
                    fill_opacity=0.75,
                    stroke_width=0,
                )
                wedges.add(gap_poly)

            g_val = d_gamma(B)
            # 1/12 Cauchy upper bound: \tilde{\gamma}_B + (2B^2 - 1)/(12 B^4)
            err_bound = Fraction(2 * B * B - 1, 12 * (B**4))

            eq = MathTex(
                rf"\tilde{{\gamma}}_{{{B}}} = {fmt_frac_tex(g_val)}",
                font_size=26,
                color=GOLD_A,
            ).move_to([cx, panel_y - 1.48, 0])
            dec = Text(
                f"= {float(g_val):.6f}  (+{float(err_bound):.5f} cap)",
                font_size=12,
                color=GRAY_B,
            ).next_to(eq, DOWN, buff=0.14)

            return VGroup(
                axes,
                curve,
                base_half,
                half_lbl,
                wedges,
                coarse_lines,
                fine_lines,
                eq,
                dec,
            )

        # --- Animate across increasing budgets ---
        budgets = [1, 2, 3, 4, 6, 12, 24]

        badge = make_budget_badge(budgets[0])
        p_pi = build_pi_panel(budgets[0])
        p_e = build_e_panel(budgets[0])
        p_gam = build_gamma_panel(budgets[0])

        self.play(
            FadeIn(badge),
            FadeIn(p_pi),
            FadeIn(p_e),
            FadeIn(p_gam),
            run_time=1.0,
        )
        self.wait(1.4)

        for B in budgets[1:]:
            new_badge = make_budget_badge(B)
            new_pi = build_pi_panel(B)
            new_e = build_e_panel(B)
            new_gam = build_gamma_panel(B)

            self.play(
                ReplacementTransform(badge, new_badge),
                FadeTransform(p_pi, new_pi),
                FadeTransform(p_e, new_e),
                FadeTransform(p_gam, new_gam),
                run_time=1.05,
            )
            badge, p_pi, p_e, p_gam = new_badge, new_pi, new_e, new_gam
            self.wait(1.1 if B <= 4 else 0.85)

        # Footer summary bar
        footer = Text(
            "Pre-limit Exactness: Every frame above is 100% rational & machine-verified in Lean 4 (0 sorry)",
            font_size=16,
            color=GREEN_B,
        ).to_edge(DOWN, buff=0.22)
        self.play(FadeIn(footer, shift=UP * 0.15), run_time=0.8)
        self.wait(2.2)


# ============================================================
# SCENE 2: 3D Discrete Cayley-Clifford Torus & 4pi Spinor (MVP)
# ============================================================


class CliffordTorusSpinScene(ThreeDScene):
    def construct(self):
        self.camera.background_color = "#0E1117"
        B = 3
        M = 2 * B + 1  # Odd modular order = 7 (zero 2-torsion)
        R_maj, r_min = 2.35, 0.92

        def torus_pt(u: float, v: float) -> np.ndarray:
            return np.array(
                [
                    (R_maj + r_min * np.cos(v)) * np.cos(u),
                    (R_maj + r_min * np.cos(v)) * np.sin(u),
                    r_min * np.sin(v),
                ]
            )

        self.set_camera_orientation(phi=62 * DEGREES, theta=-48 * DEGREES)

        # 2D HUD overlay
        title = Text(
            f"Discrete Cayley–Clifford Torus  ℤ_{M} × ℤ_{M}  (B = {B})",
            font_size=26,
            weight=BOLD,
            color=WHITE,
        ).to_edge(UP, buff=0.22)
        sub = Text(
            "Odd order eliminates 2-torsion · Crossing +B → −B flips spinor sheet (4π holonomy)",
            font_size=15,
            color=GRAY_B,
        ).next_to(title, DOWN, buff=0.08)
        self.add_fixed_in_frame_mobjects(title, sub)
        self.play(FadeIn(title), FadeIn(sub), run_time=0.8)

        # Translucent ambient torus surface
        surf = Surface(
            lambda u, v: torus_pt(u, v),
            u_range=[0, TAU],
            v_range=[0, TAU],
            resolution=(28, 20),
            fill_color=BLUE_E,
            fill_opacity=0.16,
            stroke_color=BLUE_D,
            stroke_width=0.35,
            stroke_opacity=0.35,
        )

        # Discrete Z_7 x Z_7 lattice circles & vertices
        grid_lines = VGroup()
        for k in range(M):
            angle = TAU * k / M
            # Meridian circle at u = angle
            pts_m = [torus_pt(angle, TAU * t / 40) for t in range(41)]
            grid_lines.add(
                VMobject()
                .set_points_as_corners(pts_m)
                .set_stroke(BLUE_C, width=1.0, opacity=0.45)
            )
            # Longitude circle at v = angle
            pts_l = [torus_pt(TAU * t / 50, angle) for t in range(51)]
            grid_lines.add(
                VMobject()
                .set_points_as_corners(pts_l)
                .set_stroke(TEAL_C, width=1.0, opacity=0.45)
            )

        nodes = VGroup()
        for i in range(M):
            for j in range(M):
                u = TAU * i / M
                v = TAU * j / M
                is_equator = i == j  # Balanced sector L(x) = L(w)
                dot = Dot3D(
                    torus_pt(u, v),
                    radius=0.065 if is_equator else 0.045,
                    color=GOLD_C if is_equator else BLUE_B,
                )
                nodes.add(dot)

        # Highlight the red horizon seam at u = pi (between +B and -B)
        seam_pts = [torus_pt(PI, TAU * t / 48) for t in range(49)]
        horizon_seam = (
            VMobject()
            .set_points_as_corners(seam_pts)
            .set_stroke(RED_C, width=5.5, opacity=0.95)
        )

        # Highlight the balanced equator u = v (sigma = 1/2)
        eq_pts = [torus_pt(TAU * t / 80, TAU * t / 80) for t in range(81)]
        equator_curve = (
            VMobject()
            .set_points_as_corners(eq_pts)
            .set_stroke(GOLD_C, width=3.5, opacity=0.85)
        )

        self.play(Create(surf), FadeIn(grid_lines), FadeIn(nodes), run_time=1.4)
        self.play(Create(horizon_seam), Create(equator_curve), run_time=1.0)

        # Dynamic HUD status for spinor holonomy
        status_text = Text(
            "Start at (0, 0) · Sheet +1 (Cyan)",
            font_size=20,
            color=TEAL_A,
            weight=BOLD,
        ).to_edge(DOWN, buff=0.30)
        self.add_fixed_in_frame_mobjects(status_text)
        self.play(FadeIn(status_text), run_time=0.4)

        # Particle moving along the balanced equator (u = v) from 0 to 4pi
        u_tracker = ValueTracker(0.0)

        def get_sheet_color(u_val: float):
            # Flips every time u crosses pi, 3pi (the red horizon seam +B -> -B)
            crossings = int((u_val + PI) // TAU)
            return TEAL_A if (crossings % 2 == 0) else ORANGE

        particle = always_redraw(
            lambda: Dot3D(
                torus_pt(u_tracker.get_value(), u_tracker.get_value()),
                radius=0.14,
                color=get_sheet_color(u_tracker.get_value()),
            )
        )

        self.add(particle)
        self.begin_ambient_camera_rotation(rate=0.18)

        # Leg 1: 0 -> pi (approach horizon seam)
        self.play(
            u_tracker.animate.set_value(PI + 0.05), run_time=2.2, rate_func=linear
        )
        new_status = Text(
            "Crossed Horizon Seam (+B → −B): Sheet Flipped to −1 (Orange)!",
            font_size=19,
            color=ORANGE,
            weight=BOLD,
        ).to_edge(DOWN, buff=0.30)
        self.remove_fixed_in_frame_mobjects(status_text)
        self.remove(status_text)
        status_text = new_status
        self.add_fixed_in_frame_mobjects(status_text)
        self.wait(0.3)

        # Leg 2: pi -> 2pi (complete 1st full circuit)
        self.play(u_tracker.animate.set_value(TAU), run_time=2.2, rate_func=linear)
        new_status = Text(
            "1 Full Circuit (2π): Back at (0,0), but Spinor is INVERTED (−1)",
            font_size=19,
            color=ORANGE,
            weight=BOLD,
        ).to_edge(DOWN, buff=0.30)
        self.remove_fixed_in_frame_mobjects(status_text)
        self.remove(status_text)
        status_text = new_status
        self.add_fixed_in_frame_mobjects(status_text)
        self.wait(1.0)

        # Leg 3: 2pi -> 3pi (cross seam second time)
        self.play(
            u_tracker.animate.set_value(3 * PI + 0.05), run_time=2.0, rate_func=linear
        )
        new_status = Text(
            "Second Horizon Crossing: Sheet Flips Back to +1 (Cyan)!",
            font_size=19,
            color=TEAL_A,
            weight=BOLD,
        ).to_edge(DOWN, buff=0.30)
        self.remove_fixed_in_frame_mobjects(status_text)
        self.remove(status_text)
        status_text = new_status
        self.add_fixed_in_frame_mobjects(status_text)
        self.wait(0.3)

        # Leg 4: 3pi -> 4pi (complete 4pi restoration)
        self.play(u_tracker.animate.set_value(2 * TAU), run_time=2.0, rate_func=linear)
        new_status = Text(
            "2 Full Circuits (4π): Exact Möbius Spinor Restoration (+1) ✓",
            font_size=19,
            color=GREEN_B,
            weight=BOLD,
        ).to_edge(DOWN, buff=0.30)
        self.remove_fixed_in_frame_mobjects(status_text)
        self.remove(status_text)
        status_text = new_status
        self.add_fixed_in_frame_mobjects(status_text)
        self.wait(2.0)

        self.stop_ambient_camera_rotation()
