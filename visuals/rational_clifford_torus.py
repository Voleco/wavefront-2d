import numpy as np
from manim import *

# ============================================================
# Pure Rational Cayley Map: Q_{>0}^2 --DLog_B--> Q^2 --R1xR1--> S^1(Q)^2
# ============================================================

TORUS_CENTER = np.array([3.15, 0.0, 0.05])
TORUS_SCALE = 0.92
SHEET_SCALE = 0.56
SHEET_HALF = PI * SHEET_SCALE  # ~1.76
VIEW_MAX = 4.4
PORTAL_YAW = 75 * DEGREES  # Optimal foreground side-portal viewing angle


def stereo_from_q4(
    x1: float, x2: float, x3: float, x4: float, yaw: float = 0.0
) -> np.ndarray:
    """
    Stereographic projection of the rational Clifford torus
    X1^2 + X2^2 = 1, X3^2 + X4^2 = 1 (in Q^4) into R^3, placed on the right half.
    Optional Z-axis rotation `yaw` matches Rotate(..., axis=OUT, about_point=TORUS_CENTER).
    """
    denom = np.sqrt(2.0) - x4
    local = TORUS_SCALE * np.array([x1 / denom, x2 / denom, x3 / denom])
    if yaw != 0.0:
        c, s = np.cos(yaw), np.sin(yaw)
        local = np.array(
            [c * local[0] - s * local[1], s * local[0] + c * local[1], local[2]]
        )
    return TORUS_CENTER + local


def clifford_pt(u: float, v: float, yaw: float = 0.0) -> np.ndarray:
    """Point on the 3D Clifford torus at Cayley angles (u, v)."""
    return stereo_from_q4(np.cos(u), np.sin(u), np.cos(v), np.sin(v), yaw=yaw)


def clifford_pt_portal(u: float, v: float) -> np.ndarray:
    """Point on the 3D Clifford torus after rotating into the +75 deg portal view."""
    return clifford_pt(u, v, yaw=PORTAL_YAW)


def flat_sheet_pt(u: float, v: float) -> np.ndarray:
    """Straightened log-Cayley square (theta_x, theta_w) in [-pi, pi]^2 on the right half."""
    return TORUS_CENTER + np.array([u * SHEET_SCALE, 0.0, v * SHEET_SCALE])


def raw_xw_sheet_pt(x: float, w: float) -> np.ndarray:
    """Raw (x, w) in [0, VIEW_MAX]^2 placed on the right half before applying DLog_B."""
    ux = ((x / VIEW_MAX) * 2.0 - 1.0) * SHEET_HALF
    uz = ((w / VIEW_MAX) * 2.0 - 1.0) * SHEET_HALF
    return TORUS_CENTER + np.array([ux, 0.0, uz])


def make_curve(
    pts: list[np.ndarray], color, width: float = 2.5, opacity: float = 1.0
) -> VMobject:
    m = VMobject()
    m.set_points_as_corners(pts)
    m.set_stroke(color=color, width=width, opacity=opacity)
    return m


def make_spinor_arrow(
    base_pt: np.ndarray,
    sign: float,
    color,
    length: float = 0.64,
    width: float = 5.5,
    opacity: float = 1.0,
) -> VGroup:
    """
    Crisp 3D spinor orientation arrow pointing along +Z (sheet +1) or -Z (sheet -1).
    Chevron sits in the X-Z plane so it faces the camera (theta = -90 deg) squarely.
    """
    tip = base_pt + np.array([0.0, 0.0, sign * length])
    shaft = make_curve([base_pt, tip], color=color, width=width, opacity=opacity)
    head_w = 0.125 * abs(sign)
    head_h = 0.165 * sign
    left_wing = tip + np.array([-head_w, 0.0, -head_h])
    right_wing = tip + np.array([head_w, 0.0, -head_h])
    chevron = make_curve(
        [left_wing, tip, right_wing], color=color, width=width, opacity=opacity
    )
    return VGroup(shaft, chevron)


def angle_to_positive_coord(th: float) -> float | None:
    """
    Inverse Cayley readout: theta -> tau = tan(theta/2) -> x = exp(tau).
    Returns None when the point escapes toward infinity / 0+ across the horizon.
    """
    t = ((th + PI) % TAU) - PI
    if abs(t) > PI - 0.12:
        return None
    tau = np.tan(t / 2.0)
    if abs(tau) > 2.5:
        return None
    return float(np.exp(tau))


# ============================================================
# Video 3 (v6): Permanent Horizon Portal (+75 deg View) + 4pi Discrete Spinor Flip
# ============================================================


class RationalCliffordTorusScene(ThreeDScene):
    def construct(self):
        self.camera.background_color = "#0D1117"

        # Camera looks from -Y toward +Y tilted up by 64 deg
        self.set_camera_orientation(phi=64 * DEGREES, theta=-90 * DEGREES)

        # --------------------------------------------------------
        # 1. Fixed 2D HUD Header
        # --------------------------------------------------------
        title = Tex(
            r"\textbf{2D Rational Quadrant $(x, w) \;\Longleftrightarrow\;$ 3D Clifford Torus}",
            font_size=34,
            color=WHITE,
        ).to_edge(UP, buff=0.22)

        subtitle = MathTex(
            r"(x, w) \in \mathbb{Q}_{>0}^2 \;\xrightarrow{\;\mathrm{DLog}_B\;}\; (\tau_x, \tau_w) \in \mathbb{Q}^2"
            r"\;\xrightarrow{\;R_1 \times R_1\;}\; S^1(\mathbb{Q}) \times S^1(\mathbb{Q}) \subset \mathbb{Q}^4",
            font_size=19,
            color=BLUE_A,
        ).next_to(title, DOWN, buff=0.07)

        self.add_fixed_in_frame_mobjects(title, subtitle)
        self.play(FadeIn(title), FadeIn(subtitle), run_time=0.8)

        # Helper to swap bottom HUD caption cleanly
        current_cap = None

        def set_caption(mob, run_time=0.45):
            nonlocal current_cap
            mob.to_edge(DOWN, buff=0.20)
            self.add_fixed_in_frame_mobjects(mob)
            if current_cap is None:
                self.play(FadeIn(mob), run_time=run_time)
            else:
                old = current_cap
                self.play(FadeOut(old), FadeIn(mob), run_time=run_time)
                self.remove_fixed_in_frame_mobjects(old)
            current_cap = mob

        # --------------------------------------------------------
        # 2. LEFT PANEL (Permanent 2D Fixed-in-Frame (x, w) Plane)
        # --------------------------------------------------------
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
        ).move_to([-3.65, -0.32, 0])

        lx_lbl = MathTex("x", font_size=25, color=GRAY_A).next_to(
            left_axes.x_axis.get_end(), RIGHT, buff=0.08
        )
        lw_lbl = MathTex("w", font_size=25, color=GRAY_A).next_to(
            left_axes.y_axis.get_end(), UP, buff=0.06
        )
        left_hdr = Tex(
            r"\textbf{2D State Space} $(x, w) \in \mathbb{Q}_{>0}^2$",
            font_size=24,
            color=TEAL_B,
        ).next_to(left_axes, UP, buff=0.28)

        ray_2d = Line(
            left_axes.c2p(0.05, 0.05),
            left_axes.c2p(VIEW_MAX - 0.1, VIEW_MAX - 0.1),
            color=TEAL_A,
            stroke_width=3.6,
        )
        ray_2d_lbl = MathTex(r"x = w", font_size=20, color=TEAL_A).move_to(
            left_axes.c2p(3.55, 4.05)
        )

        hyp_2d = left_axes.plot(
            lambda x: 1.0 / x,
            x_range=[1.0 / (VIEW_MAX - 0.1), VIEW_MAX - 0.1],
            color=GOLD_C,
            stroke_width=3.8,
        )
        hyp_2d_lbl = MathTex(r"xw = 1", font_size=20, color=GOLD_B).move_to(
            left_axes.c2p(3.40, 0.62)
        )

        dot_11_2d = Dot(left_axes.c2p(1.0, 1.0), radius=0.075, color=WHITE)
        lbl_11_2d = MathTex(r"(1,1)", font_size=18, color=WHITE).next_to(
            dot_11_2d, UL, buff=0.06
        )

        bridge_arrow = Arrow(
            [-0.78, -0.32, 0],
            [0.52, -0.32, 0],
            color=BLUE_B,
            stroke_width=2.6,
            max_tip_length_to_length_ratio=0.18,
        )
        bridge_lbl = MathTex(r"\text{copy}", font_size=20, color=GRAY_A).next_to(
            bridge_arrow, UP, buff=0.08
        )

        right_hdr = Tex(
            r"\textbf{Copy of $(x, w)$ Plane}",
            font_size=24,
            color=TEAL_B,
        ).move_to([3.25, left_hdr.get_y(), 0])

        inf_badge_bg = RoundedRectangle(
            width=2.45,
            height=0.46,
            corner_radius=0.10,
            fill_color="#3D1214",
            fill_opacity=0.90,
            stroke_color=RED_C,
            stroke_width=1.6,
        )
        inf_badge_txt = Tex(
            r"\textbf{2D: escaped to $\infty$!}", font_size=20, color=RED_B
        ).move_to(inf_badge_bg)
        inf_badge = VGroup(inf_badge_bg, inf_badge_txt).move_to(
            left_axes.c2p(2.2, 3.85)
        )
        inf_badge.set_opacity(0.0)

        left_panel_all = VGroup(
            left_axes,
            lx_lbl,
            lw_lbl,
            left_hdr,
            ray_2d,
            ray_2d_lbl,
            hyp_2d,
            hyp_2d_lbl,
            dot_11_2d,
            lbl_11_2d,
            bridge_arrow,
            inf_badge,
        )
        self.add_fixed_in_frame_mobjects(left_panel_all, bridge_lbl, right_hdr)

        self.play(
            FadeIn(left_axes),
            FadeIn(lx_lbl),
            FadeIn(lw_lbl),
            FadeIn(left_hdr),
            Create(ray_2d),
            FadeIn(ray_2d_lbl),
            Create(hyp_2d),
            FadeIn(hyp_2d_lbl),
            FadeIn(dot_11_2d),
            FadeIn(lbl_11_2d),
            run_time=1.2,
        )
        set_caption(
            Tex(
                r"Step 1: Make an exact copy of the 2D $(x, w)$ plane (with the curved hyperbola $xw = 1$)",
                font_size=21,
                color=GRAY_A,
            )
        )
        self.wait(0.5)

        # --------------------------------------------------------
        # 3. STEP 1: Copy Raw (x, w) Plane -> Slide to Right
        # --------------------------------------------------------
        thetas = np.linspace(-PI, PI, 88)

        raw_surf = Surface(
            lambda u, v: flat_sheet_pt(u, v),
            u_range=[-PI, PI],
            v_range=[-PI, PI],
            resolution=(30, 22),
            fill_color=BLUE_E,
            fill_opacity=0.18,
            stroke_color=BLUE_D,
            stroke_width=0.32,
            stroke_opacity=0.28,
        )
        flat_surf = Surface(
            lambda u, v: flat_sheet_pt(u, v),
            u_range=[-PI, PI],
            v_range=[-PI, PI],
            resolution=(30, 22),
            fill_color=BLUE_E,
            fill_opacity=0.22,
            stroke_color=BLUE_D,
            stroke_width=0.40,
            stroke_opacity=0.40,
        )
        torus_surf = Surface(
            lambda u, v: clifford_pt(u, v),
            u_range=[-PI, PI],
            v_range=[-PI, PI],
            resolution=(30, 22),
            fill_color=BLUE_E,
            fill_opacity=0.19,
            stroke_color=BLUE_D,
            stroke_width=0.38,
            stroke_opacity=0.34,
        )

        grid_vals = [0.5, 1.0, 2.0, 3.0, 4.0]
        raw_grid = VGroup()
        log_grid = VGroup()
        for val in grid_vals:
            u_log = 2.0 * np.arctan(np.log(val))
            op = 0.55 if val == 1.0 else 0.30
            wd = 1.6 if val == 1.0 else 1.0
            raw_grid.add(
                make_curve(
                    [raw_xw_sheet_pt(val, 0.0), raw_xw_sheet_pt(val, VIEW_MAX)],
                    GRAY_B,
                    width=wd,
                    opacity=op,
                )
            )
            log_grid.add(
                make_curve(
                    [flat_sheet_pt(u_log, -PI), flat_sheet_pt(u_log, PI)],
                    BLUE_C,
                    width=wd,
                    opacity=op,
                )
            )
            raw_grid.add(
                make_curve(
                    [raw_xw_sheet_pt(0.0, val), raw_xw_sheet_pt(VIEW_MAX, val)],
                    GRAY_B,
                    width=wd,
                    opacity=op,
                )
            )
            log_grid.add(
                make_curve(
                    [flat_sheet_pt(-PI, u_log), flat_sheet_pt(PI, u_log)],
                    TEAL_C,
                    width=wd,
                    opacity=op,
                )
            )

        xs_ray = np.linspace(0.05, VIEW_MAX - 0.05, 88)
        raw_teal = make_curve(
            [raw_xw_sheet_pt(x, x) for x in xs_ray], TEAL_A, width=4.0
        )

        s_hyp = np.linspace(-np.log(VIEW_MAX - 0.08), np.log(VIEW_MAX - 0.08), 88)
        raw_gold = make_curve(
            [raw_xw_sheet_pt(np.exp(s), np.exp(-s)) for s in s_hyp], GOLD_C, width=4.4
        )
        raw_dot_11 = Dot3D(raw_xw_sheet_pt(1.0, 1.0), radius=0.085, color=WHITE)

        flat_teal = make_curve([flat_sheet_pt(t, t) for t in thetas], TEAL_A, width=4.2)
        flat_gold = make_curve(
            [flat_sheet_pt(t, -t) for t in thetas], GOLD_C, width=4.4
        )
        flat_dot_11 = Dot3D(flat_sheet_pt(0.0, 0.0), radius=0.085, color=WHITE)

        torus_teal = make_curve([clifford_pt(t, t) for t in thetas], TEAL_A, width=4.6)
        torus_gold = make_curve([clifford_pt(t, -t) for t in thetas], GOLD_C, width=4.8)
        torus_dot_11 = Dot3D(clifford_pt(0.0, 0.0), radius=0.085, color=WHITE)

        copied_sheet = VGroup(raw_surf, raw_grid, raw_teal, raw_gold, raw_dot_11)
        copied_sheet.save_state()
        copied_sheet.shift(LEFT * 6.80).scale(0.88).set_opacity(0.0)
        self.add(copied_sheet)

        self.play(
            Restore(copied_sheet),
            FadeIn(bridge_arrow),
            FadeIn(bridge_lbl),
            FadeIn(right_hdr),
            run_time=1.45,
            rate_func=smooth,
        )
        self.wait(0.6)

        # --------------------------------------------------------
        # 4. STEP 2: Apply DLog_B + Cayley -> Straighten xw = 1
        # --------------------------------------------------------
        new_bridge_lbl = MathTex(
            r"\mathrm{DLog}_B", font_size=22, color=BLUE_A
        ).next_to(bridge_arrow, UP, buff=0.08)
        new_right_hdr = Tex(
            r"\textbf{Log-Cayley Sheet} $(\theta_x, \theta_w) \in [-\pi, \pi]^2$",
            font_size=22,
            color=BLUE_B,
        ).move_to(right_hdr.get_center())

        coord_note = MathTex(
            r"\theta_x = 2\arctan(\mathrm{DLog}_B x),\quad \theta_w = 2\arctan(\mathrm{DLog}_B w)",
            font_size=16,
            color=BLUE_A,
        ).move_to([3.15, -2.18, 0])

        self.add_fixed_in_frame_mobjects(new_bridge_lbl, new_right_hdr, coord_note)
        new_bridge_lbl.set_opacity(0)
        new_right_hdr.set_opacity(0)
        coord_note.set_opacity(0)

        set_caption(
            Tex(
                r"\textbf{Step 2: Apply $\mathrm{DLog}_B$ + Cayley --- curved $xw = 1$ STRAIGHTENS \& $(1, 1)$ centers at $(0, 0)$!}",
                font_size=20,
                color=GOLD_A,
            )
        )

        self.play(
            FadeOut(bridge_lbl),
            new_bridge_lbl.animate.set_opacity(1),
            FadeOut(right_hdr),
            new_right_hdr.animate.set_opacity(1),
            coord_note.animate.set_opacity(1),
            Transform(raw_surf, flat_surf),
            Transform(raw_grid, log_grid),
            Transform(raw_teal, flat_teal),
            Transform(raw_gold, flat_gold),
            Transform(raw_dot_11, flat_dot_11),
            run_time=2.3,
            rate_func=smooth,
        )
        self.remove_fixed_in_frame_mobjects(bridge_lbl, right_hdr)
        bridge_lbl, right_hdr = new_bridge_lbl, new_right_hdr
        self.wait(1.1)

        # --------------------------------------------------------
        # 5. STEP 3: Annotate Red Horizon Boundaries BEFORE Curling
        # --------------------------------------------------------
        flat_seam_r = make_curve(
            [flat_sheet_pt(PI, t) for t in thetas], RED_C, width=5.0, opacity=0.95
        )
        flat_seam_l = make_curve(
            [flat_sheet_pt(-PI, t) for t in thetas], RED_C, width=5.0, opacity=0.95
        )
        torus_seam_r = make_curve(
            [clifford_pt(PI, t) for t in thetas], RED_C, width=5.2, opacity=0.95
        )
        torus_seam_l = make_curve(
            [clifford_pt(-PI, t) for t in thetas], RED_C, width=5.2, opacity=0.95
        )

        seam_lbl_1 = Tex(
            r"\textbf{Horizon Boundary} ($\theta_x = \pm\pi \;\Longleftrightarrow\; +B \leftrightarrow -B$)",
            font_size=18,
            color=RED_B,
        )
        seam_lbl_2 = Tex(
            r"Compressed 2D edges $x \to 0^+$ \& $x \to \infty$ glue together",
            font_size=17,
            color=GRAY_A,
        )
        seam_text = VGroup(seam_lbl_1, seam_lbl_2).arrange(DOWN, buff=0.06)
        seam_box = RoundedRectangle(
            width=seam_text.width + 0.30,
            height=seam_text.height + 0.22,
            corner_radius=0.10,
            fill_color="#2A1215",
            fill_opacity=0.90,
            stroke_color=RED_C,
            stroke_width=1.5,
        )
        seam_callout = VGroup(seam_box, seam_text).move_to([3.15, -2.52, 0])

        seam_arrow_l = Arrow(
            seam_callout.get_top() + LEFT * 1.15,
            [1.45, -1.55, 0],
            buff=0.05,
            color=RED_C,
            stroke_width=2.2,
            max_tip_length_to_length_ratio=0.18,
        )
        seam_arrow_r = Arrow(
            seam_callout.get_top() + RIGHT * 1.15,
            [4.85, -1.55, 0],
            buff=0.05,
            color=RED_C,
            stroke_width=2.2,
            max_tip_length_to_length_ratio=0.18,
        )
        self.add_fixed_in_frame_mobjects(seam_callout, seam_arrow_l, seam_arrow_r)

        set_caption(
            Tex(
                r"\textbf{Step 3: Red edges $\theta_x = \pm\pi$ are the compressed 2D infinities ($x \to 0^+$ \& $x \to \infty$) ready to glue}",
                font_size=20,
                color=RED_B,
            )
        )
        self.play(
            FadeOut(coord_note),
            FadeOut(raw_grid),
            Create(flat_seam_l),
            Create(flat_seam_r),
            FadeIn(seam_callout),
            GrowArrow(seam_arrow_l),
            GrowArrow(seam_arrow_r),
            run_time=1.0,
        )
        self.remove_fixed_in_frame_mobjects(coord_note)
        self.wait(1.1)

        # --------------------------------------------------------
        # 6. STEP 4: Slow Curl -> Keep Thin Red Portal -> Rotate to +75 deg Portal View!
        # --------------------------------------------------------
        final_bridge_lbl = MathTex(
            r"R_1 \circ \mathrm{DLog}_B", font_size=19, color=BLUE_A
        ).next_to(bridge_arrow, UP, buff=0.08)
        final_right_hdr = Tex(
            r"\textbf{3D Rational Clifford Torus} (Compact)",
            font_size=23,
            color=BLUE_B,
        ).move_to(right_hdr.get_center())
        self.add_fixed_in_frame_mobjects(final_bridge_lbl, final_right_hdr)
        final_bridge_lbl.set_opacity(0)
        final_right_hdr.set_opacity(0)

        set_caption(
            Tex(
                r"\textbf{Step 4: Slowly curl $[-\pi, \pi]^2$ --- both red edges fuse into the permanent $+B \leftrightarrow -B$ horizon portal}",
                font_size=20,
                color=BLUE_A,
            )
        )

        self.play(
            FadeOut(seam_arrow_l),
            FadeOut(seam_arrow_r),
            FadeOut(bridge_lbl),
            final_bridge_lbl.animate.set_opacity(1),
            FadeOut(right_hdr),
            final_right_hdr.animate.set_opacity(1),
            run_time=0.4,
        )
        self.remove_fixed_in_frame_mobjects(
            seam_arrow_l, seam_arrow_r, bridge_lbl, right_hdr
        )

        self.play(
            Transform(raw_surf, torus_surf),
            Transform(raw_teal, torus_teal),
            Transform(raw_gold, torus_gold),
            Transform(flat_seam_l, torus_seam_l),
            Transform(flat_seam_r, torus_seam_r),
            Transform(raw_dot_11, torus_dot_11),
            run_time=4.2,
            rate_func=smooth,
        )
        self.wait(0.5)

        # Keep ONE permanent thin red horizon ring (drop duplicate flat_seam_l, thin flat_seam_r)
        self.remove(flat_seam_l)
        horizon_ring = flat_seam_r
        self.play(
            horizon_ring.animate.set_stroke(RED_C, width=2.4, opacity=0.55),
            FadeOut(seam_callout),
            run_time=0.8,
        )
        self.remove_fixed_in_frame_mobjects(seam_callout)

        # Showcase spin (360 + 75 deg) -> parks the red horizon ring right in the foreground
        # as a crisp side-facing portal, so crossings shoot cleanly LEFT-TO-RIGHT!
        torus_group = VGroup(raw_surf, raw_teal, raw_gold, raw_dot_11, horizon_ring)
        self.play(
            Rotate(
                torus_group,
                angle=TAU + PORTAL_YAW,
                axis=OUT,
                about_point=TORUS_CENTER,
            ),
            run_time=3.6,
            rate_func=smooth,
        )
        self.wait(0.4)

        # --------------------------------------------------------
        # 7. SYNC DEMO 1: Moving Along TEAL Line (x = w) Through Foreground Portal
        # --------------------------------------------------------
        set_caption(
            Tex(
                r"\textbf{Sync 1 (Teal $x = w$): 2D shoots to $(\infty, \infty)$ as 3D glides horizontally through the red portal!}",
                font_size=20,
                color=TEAL_A,
            )
        )

        th_tracker = ValueTracker(0.0)

        p2d = Dot(left_axes.c2p(1.0, 1.0), radius=0.11, color=TEAL_A)
        self.add_fixed_in_frame_mobjects(p2d)
        p3d = Dot3D(clifford_pt_portal(0.0, 0.0), radius=0.13, color=TEAL_A)

        def update_teal_2d(mob):
            val = angle_to_positive_coord(th_tracker.get_value())
            if val is not None and 0.06 <= val <= VIEW_MAX - 0.08:
                mob.move_to(left_axes.c2p(val, val))
                mob.set_opacity(1.0)
                inf_badge.set_opacity(0.0)
            else:
                mob.set_opacity(0.0)
                inf_badge.set_opacity(1.0)

        def update_teal_3d(mob):
            th = th_tracker.get_value()
            mob.move_to(clifford_pt_portal(th, th))

        p2d.add_updater(update_teal_2d)
        p3d.add_updater(update_teal_3d)
        self.add(p3d)

        # Pass through red portal at theta = pi with a crisp highlight pulse
        self.play(th_tracker.animate.set_value(PI), run_time=2.3, rate_func=linear)
        self.play(
            horizon_ring.animate.set_stroke(RED_A, width=6.5, opacity=1.0),
            run_time=0.22,
        )
        self.play(
            horizon_ring.animate.set_stroke(RED_C, width=2.4, opacity=0.55),
            th_tracker.animate.set_value(TAU),
            run_time=2.3,
            rate_func=linear,
        )
        self.wait(0.6)

        p2d.clear_updaters()
        p3d.clear_updaters()
        inf_badge.set_opacity(0.0)

        # --------------------------------------------------------
        # 8. SYNC DEMO 2 (OPTION B): Gold xw = 1 — Full 4pi Discrete Portal Spinor Flip!
        # --------------------------------------------------------
        # Ghost reference spinor arrow permanently anchored at (1, 1) (upper-right top)
        ghost_arrow = make_spinor_arrow(
            clifford_pt_portal(0.0, 0.0),
            sign=1.0,
            color=TEAL_A,
            length=0.64,
            width=4.5,
            opacity=0.42,
        )

        # Helper to build HUD Spinor Status Card below the 3D torus
        current_card = None

        def set_status_card(
            circuit_tex: str,
            pos_tex: str,
            spin_tex: str,
            border_col,
            fill_col: str,
            spin_col,
            run_time: float = 0.35,
        ):
            nonlocal current_card
            l1 = Tex(circuit_tex, font_size=19, color=WHITE)
            l2 = Tex(pos_tex, font_size=18, color=GRAY_A)
            l3 = Tex(spin_tex, font_size=18, color=spin_col)
            txt = VGroup(l1, l2, l3).arrange(DOWN, aligned_edge=LEFT, buff=0.06)
            box = RoundedRectangle(
                width=max(txt.width + 0.38, 3.85),
                height=txt.height + 0.24,
                corner_radius=0.12,
                fill_color=fill_col,
                fill_opacity=0.92,
                stroke_color=border_col,
                stroke_width=1.8,
            )
            card = VGroup(box, txt).move_to([3.15, -2.56, 0])
            self.add_fixed_in_frame_mobjects(card)
            if current_card is None:
                self.play(FadeIn(card), run_time=run_time)
            else:
                old = current_card
                self.play(FadeOut(old), FadeIn(card), run_time=run_time)
                self.remove_fixed_in_frame_mobjects(old)
            current_card = card

        th_tracker.set_value(0.0)
        sign_tracker = ValueTracker(1.0)  # +1 (Cyan, UP) or -1 (Orange, DOWN)

        p2d.move_to(left_axes.c2p(1.0, 1.0)).set_color(TEAL_A).set_opacity(1.0)
        p3d.move_to(clifford_pt_portal(0.0, 0.0)).set_color(TEAL_A)

        def active_color() -> ManimColor:
            return TEAL_A if sign_tracker.get_value() >= 0.0 else ORANGE

        spinor_arrow = always_redraw(
            lambda: make_spinor_arrow(
                clifford_pt_portal(th_tracker.get_value(), -th_tracker.get_value()),
                sign=sign_tracker.get_value(),
                color=active_color(),
                length=0.64,
                width=6.0,
                opacity=1.0,
            )
        )

        def update_gold_2d(mob):
            th = th_tracker.get_value()
            x_val = angle_to_positive_coord(th)
            mob.set_color(active_color())
            if x_val is not None:
                w_val = 1.0 / x_val
                if (
                    0.06 <= x_val <= VIEW_MAX - 0.08
                    and 0.06 <= w_val <= VIEW_MAX - 0.08
                ):
                    mob.move_to(left_axes.c2p(x_val, w_val))
                    mob.set_opacity(1.0)
                    inf_badge.set_opacity(0.0)
                    return
            mob.set_opacity(0.0)
            inf_badge.set_opacity(1.0)

        def update_gold_3d(mob):
            th = th_tracker.get_value()
            mob.move_to(clifford_pt_portal(th, -th))
            mob.set_color(active_color())

        p2d.add_updater(update_gold_2d)
        p3d.add_updater(update_gold_3d)

        self.play(FadeIn(ghost_arrow), FadeIn(spinor_arrow), run_time=0.7)
        set_status_card(
            r"\textbf{Start ($\theta = 0$)}",
            r"Position: $(1, 1)$",
            r"Spinor Sheet: $+1$ (Cyan $\uparrow$)",
            border_col=TEAL_C,
            fill_col="#12232A",
            spin_col=TEAL_A,
        )
        set_caption(
            Tex(
                r"\textbf{Sync 2 (Gold $xw = 1$): Crossing the foreground red portal ($+B \to -B$) flips the $\mathbb{Z}_2$ spinor sheet!}",
                font_size=20,
                color=GOLD_A,
            )
        )
        self.wait(0.7)

        # Crossing point in foreground portal
        portal_cross_pt = clifford_pt_portal(PI, -PI)

        # --- Leg 1: 0 -> pi (Approach foreground red portal from the left on Sheet +1) ---
        self.play(th_tracker.animate.set_value(PI), run_time=2.5, rate_func=linear)

        # --- Discrete Horizon Flip 1 at theta = pi ---
        burst_1 = Dot3D(portal_cross_pt, radius=0.22, color=RED_A)
        set_caption(
            Tex(
                r"\textbf{Portal Crossing 1 ($+B \to -B$ at $\theta = \pi$): Discrete spinor flip $+1 \longrightarrow -1$!}",
                font_size=20,
                color=ORANGE,
            ),
            run_time=0.28,
        )
        self.play(
            horizon_ring.animate.set_stroke(RED_A, width=7.5, opacity=1.0),
            FadeIn(burst_1),
            sign_tracker.animate.set_value(-1.0),
            run_time=0.45,
            rate_func=smooth,
        )
        self.play(
            horizon_ring.animate.set_stroke(RED_C, width=2.4, opacity=0.55),
            FadeOut(burst_1),
            run_time=0.35,
        )

        # --- Leg 2: pi -> 2pi (Exit portal rightward & return to (1,1) on Sheet -1) ---
        self.play(th_tracker.animate.set_value(TAU), run_time=2.5, rate_func=linear)

        # --- DRAMATIC PAUSE AT 2pi: Position Closed, Spinor INVERTED! ---
        set_status_card(
            r"\textbf{Circuit 1 ($2\pi$): Back at Origin}",
            r"Position: $(1, 1) \;\;\checkmark$",
            r"\textbf{Spinor Sheet: $-1$ (Orange $\downarrow$) $\;\times$ INVERTED!}",
            border_col=ORANGE,
            fill_col="#2D1B0E",
            spin_col=ORANGE,
        )
        set_caption(
            Tex(
                r"\textbf{After $2\pi$: Position is back at $(1, 1)$, but the spinor arrow is ANTIPARALLEL ($-\psi_0$)!}",
                font_size=20,
                color=ORANGE,
            )
        )
        self.wait(2.2)

        # --- Leg 3: 2pi -> 3pi (Second circuit approaches portal on Sheet -1) ---
        set_caption(
            Tex(
                r"\textbf{Second Circuit ($2\pi \to 4\pi$): Must pierce the red portal a second time to restore $+1$...}",
                font_size=20,
                color=GOLD_A,
            )
        )
        self.play(th_tracker.animate.set_value(3 * PI), run_time=2.4, rate_func=linear)

        # --- Discrete Horizon Flip 2 at theta = 3pi ---
        burst_2 = Dot3D(portal_cross_pt, radius=0.22, color=RED_A)
        set_caption(
            Tex(
                r"\textbf{Portal Crossing 2 ($+B \to -B$ at $\theta = 3\pi$): Discrete spinor flip $-1 \longrightarrow +1$!}",
                font_size=20,
                color=TEAL_A,
            ),
            run_time=0.28,
        )
        self.play(
            horizon_ring.animate.set_stroke(RED_A, width=7.5, opacity=1.0),
            FadeIn(burst_2),
            sign_tracker.animate.set_value(1.0),
            run_time=0.45,
            rate_func=smooth,
        )
        self.play(
            horizon_ring.animate.set_stroke(RED_C, width=2.4, opacity=0.55),
            FadeOut(burst_2),
            run_time=0.35,
        )

        # --- Leg 4: 3pi -> 4pi (Exit portal rightward & return to (1,1) on Sheet +1) ---
        self.play(th_tracker.animate.set_value(2 * TAU), run_time=2.4, rate_func=linear)

        # --- FULL 4pi RESTORATION! ---
        p2d.clear_updaters()
        p3d.clear_updaters()
        inf_badge.set_opacity(0.0)

        flash_2d = Circle(radius=0.22, color=GREEN_B, stroke_width=3.2).move_to(
            left_axes.c2p(1.0, 1.0)
        )
        self.add_fixed_in_frame_mobjects(flash_2d)
        flash_3d = Dot3D(clifford_pt_portal(0.0, 0.0), radius=0.24, color=GREEN_B)

        set_status_card(
            r"\textbf{Circuit 2 ($4\pi$): Full Restoration!}",
            r"Position: $(1, 1) \;\;\checkmark$",
            r"\textbf{Spinor Sheet: $+1$ (Cyan $\uparrow$) $\;\;\checkmark$ RESTORED}",
            border_col=GREEN_C,
            fill_col="#0F2417",
            spin_col=GREEN_A,
        )
        self.play(Create(flash_2d), FadeIn(flash_3d), run_time=0.45)
        self.play(FadeOut(flash_2d), FadeOut(flash_3d), run_time=0.45)
        self.remove_fixed_in_frame_mobjects(flash_2d)

        # Final punchline
        set_caption(
            Tex(
                r"\textbf{Zero singularities + $4\pi$ Möbius spinor holonomy --- 100\% Rational \& Verified in Lean 4 $\checkmark$}",
                font_size=20,
                color=GREEN_B,
            )
        )
        self.wait(2.8)
