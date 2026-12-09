#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for ARR-2026-0PJHG1P2B09S2SXM v2."""
from __future__ import annotations

import math
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
    "figure.dpi": 300,
})

FIG_DIR = pathlib.Path(__file__).resolve().parents[1] / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85))

    # Panel (a): Popoviciu constant c_ad(N_c)^2
    ncs = np.arange(2, 11)
    even_nc = ncs[ncs % 2 == 0]
    odd_nc = ncs[ncs % 2 == 1]
    c_even = 2.0 / even_nc
    c_odd = 2.0 * odd_nc / (odd_nc**2 - 1.0)
    nc_cont = np.linspace(2.0, 10.2, 200)
    ax1.plot(nc_cont, 2.0 / nc_cont, "--", color="#64748b", lw=1.2, label=r"Even floor $2/N_c$")
    ax1.plot(nc_cont, 2.0 * nc_cont / (nc_cont**2 - 1.0), ":", color="#b45309", lw=1.3, label=r"Odd branch $2N_c/(N_c^2-1)$")
    ax1.scatter(even_nc, c_even, s=48, color="#1d4ed8", zorder=4, label=r"Even $N_c$ exact")
    ax1.scatter(odd_nc, c_odd, s=54, marker="D", color="#d97706", zorder=5, label=r"Odd $N_c$ sharp")
    ax1.annotate(r"$\mathrm{SU}(2): 1$", (2, 1.0), xytext=(2.55, 0.96), fontsize=8.3, color="#1d4ed8")
    ax1.annotate(r"$\mathrm{SU}(3): 3/4$", (3, 0.75), xytext=(3.45, 0.78), fontsize=8.3, color="#b45309")
    ax1.set_xlabel(r"Color rank $N_c$")
    ax1.set_ylabel(r"Sharp adjoint constant $c_{\mathrm{ad}}(N_c)^2$")
    ax1.set_title(r"(a) Sharp $\mathfrak{su}(N_c)$ Popoviciu Adjoint Constant")
    ax1.set_xlim(1.7, 10.4)
    ax1.set_ylim(0.12, 1.09)
    ax1.legend(loc="upper right", framealpha=0.92)

    # Panel (b): Universal d=2 propagator ceiling vs L
    Ls = np.arange(3, 25)
    Ltan2 = (Ls**2) * np.tan(np.pi / Ls) ** 2
    bound_su2 = (8.0 / 3.0) * Ltan2
    bound_su3 = (4.0 / 3.0) * Ltan2
    ax2.plot(Ls, bound_su2, "o-", ms=4.2, lw=1.6, color="#1d4ed8", label=r"$\mathrm{SU}(2)$ ceiling ($72 \to 8\pi^2/3$)")
    ax2.plot(Ls, bound_su3, "s-", ms=4.0, lw=1.6, color="#0f766e", label=r"$\mathrm{SU}(3)$ ceiling ($36 \to 4\pi^2/3$)")
    ax2.axhline(8.0 * np.pi**2 / 3.0, color="#1d4ed8", ls="--", lw=1.0, alpha=0.65)
    ax2.axhline(4.0 * np.pi**2 / 3.0, color="#0f766e", ls="--", lw=1.0, alpha=0.65)
    ax2.annotate(r"$72/g^2$ at $L=3$", (3, 72), xytext=(5.2, 68), arrowprops=dict(arrowstyle="->", lw=0.8, color="#1d4ed8"), fontsize=8.2, color="#1d4ed8")
    ax2.annotate(r"$36/g^2$ at $L=3$", (3, 36), xytext=(5.5, 42), arrowprops=dict(arrowstyle="->", lw=0.8, color="#0f766e"), fontsize=8.2, color="#0f766e")
    ax2.set_xlabel(r"Lattice extent $L$ ($L \geq 3$)")
    ax2.set_ylabel(r"Deterministic $d=2$ ceiling $g^2 D_{d=2}(0)$")
    ax2.set_title(r"(b) Universal $d=2$ Gribov-Horizon Bound on $\Omega^{\mathrm{link}}$")
    ax2.set_xlim(2.5, 24.5)
    ax2.set_ylim(0, 79)
    ax2.legend(loc="upper right", framealpha=0.92)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(FIG_DIR / "fig1_operator_and_horizon_bounds.pdf", bbox_inches="tight")
    plt.close(fig)


def sv1_d3(L: int) -> float:
    ks = 2.0 * np.pi * np.arange(L) / L
    q1, q2, q3 = np.meshgrid(ks, ks, ks, indexing="ij")
    qh = 4.0 * (np.sin(q1 / 2.0) ** 2 + np.sin(q2 / 2.0) ** 2 + np.sin(q3 / 2.0) ** 2)
    mask = qh > 0
    I1 = np.sum(1.0 / qh[mask]) / (L**3)
    tI1 = np.sum(np.sin(q1[mask]) ** 2 / (qh[mask] ** 2)) / (L**3)
    return float(2.0 * tI1 - I1 / 3.0)


def sv1_d4(L: int) -> float:
    ks = 2.0 * np.pi * np.arange(L) / L
    s_half = 4.0 * np.sin(ks / 2.0) ** 2
    s_full = np.sin(ks) ** 2
    qh = s_half[:, None, None, None] + s_half[None, :, None, None] + s_half[None, None, :, None] + s_half[None, None, None, :]
    mask = qh > 0
    I1 = np.sum(1.0 / qh[mask]) / (L**4)
    sf1 = np.broadcast_to(s_full[:, None, None, None], qh.shape)
    tI1 = np.sum(sf1[mask] / (qh[mask] ** 2)) / (L**4)
    return float(2.0 * tI1 - I1 / 4.0)


def g4_shift(L: int, d: int) -> float:
    """Exact Fourier-space Delta_m2 / (g^4 N_c^2) for M^link."""
    N = L**d
    grid = np.indices((L,) * d).reshape(d, -1).T
    qs = 2.0 * np.pi * grid[1:] / L  # drop q=0
    M = qs.shape[0]
    qh = np.sum(4.0 * np.sin(qs / 2.0) ** 2, axis=1)
    sq0 = np.sin(qs[:, 0])
    # Compute in chunks for memory safety
    t1 = 0.0
    t2 = 0.0
    for i in range(M):
        q = qs[i]
        diff = q[None, :] - qs
        kh = np.sum(4.0 * np.sin(diff / 2.0) ** 2, axis=1)
        valid = kh > 1e-12
        summ = q[None, :] + qs[valid]
        S = np.sum(np.sin(summ / 2.0) ** 2, axis=1)
        ph_v = qh[valid]
        kh_v = kh[valid]
        Kqp = S - ((ph_v - qh[i]) ** 2) / (4.0 * kh_v)
        t1 += np.sum((sq0[i] ** 2) * Kqp / ((qh[i] ** 3) * ph_v * kh_v))
        t2 += np.sum((sq0[i] * sq0[valid]) * Kqp / ((qh[i] ** 2) * (ph_v ** 2) * kh_v))
    return float((2.0 * t1 + 0.5 * t2) / (N**2))


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85))

    # Panel (a): S_v1(L) in d=3 (sign flip at L=42) and d=4 (persistent negative)
    Ls3 = [4, 6, 8, 12, 16, 20, 26, 32, 38, 41, 42, 46, 52, 60]
    vals3 = [sv1_d3(L) for L in Ls3]
    Ls4 = [4, 6, 8, 10, 12, 16, 20]
    vals4 = [sv1_d4(L) for L in Ls4]

    ax1.axhline(0.0, color="#111827", lw=0.9)
    ax1.plot(Ls3, vals3, "o-", ms=4.2, lw=1.6, color="#1d4ed8", label=r"$d=3$: flips sign at $L_*(3)=42$")
    ax1.plot(Ls4, vals4, "s-", ms=4.2, lw=1.5, color="#dc2626", label=r"$d=4$: remains negative")
    ax1.axhline(0.001820673, color="#1d4ed8", ls="--", lw=1.0, alpha=0.65, label=r"$d=3$ limit $+0.001821$")
    ax1.axhline(-0.008799957, color="#dc2626", ls="--", lw=1.0, alpha=0.65, label=r"$d=4$ limit $-0.008800$")
    ax1.axvline(42, color="#0f766e", ls=":", lw=1.2)
    ax1.annotate(r"$L_*(3)=42$", (42, 0.000028), xytext=(44.5, -0.0045),
                 arrowprops=dict(arrowstyle="->", lw=0.9, color="#0f766e"), fontsize=8.4, color="#0f766e", fontweight="bold")
    ax1.set_xlabel(r"Lattice extent $L$")
    ax1.set_ylabel(r"Forward-difference curvature sum $S_{\mathrm{v1}}(L)$")
    ax1.set_title(r"(a) Exact $d=3$ Sign Flip vs. $d=4$ Negativity of $S_{\mathrm{v1}}(L)$")
    ax1.set_xlim(2, 63)
    ax1.set_ylim(-0.022, 0.0045)
    ax1.legend(loc="lower right", framealpha=0.92, fontsize=7.8)

    # Panel (b): Exact O(g^4) two-loop shift Delta m^2 / (g^4 N_c^2)
    L_d2 = [3, 4, 5, 6, 8, 10]
    g4_d2 = [g4_shift(L, 2) for L in L_d2]
    L_d3 = [3, 4, 5, 6, 7, 8]
    g4_d3 = [g4_shift(L, 3) for L in L_d3]
    L_d4 = [3, 4, 5, 6]
    g4_d4 = [g4_shift(L, 4) for L in L_d4]

    ax2.semilogy(L_d2, g4_d2, "o-", ms=4.5, lw=1.6, color="#d97706", label=r"$d=2$: $\Theta(L^2)$ IR growth")
    ax2.semilogy(L_d3, g4_d3, "s-", ms=4.5, lw=1.6, color="#1d4ed8", label=r"$d=3$: $\Theta(\ln L)$ IR growth")
    ax2.semilogy(L_d4, g4_d4, "^-", ms=4.8, lw=1.6, color="#0f766e", label=r"$d=4$: $\to c_4 > 0$ (non-vanishing!)")
    ax2.annotate(r"Exact $\frac{23}{46656}$ ($L{=}3,d{=}2$)", (3, g4_d2[0]), xytext=(4.3, 0.00028),
                 arrowprops=dict(arrowstyle="->", lw=0.85, color="#b45309"), fontsize=8.0, color="#b45309")
    ax2.set_xlabel(r"Lattice extent $L$")
    ax2.set_ylabel(r"Two-loop shift $\Delta m_{\mathrm{eff},g^4}^2(L) / (g^4 N_c^2)$")
    ax2.set_title(r"(b) Non-Vanishing $O(g^4)$ Fluctuation Curvature Shift")
    ax2.set_xlim(2.5, 10.6)
    ax2.set_ylim(5e-5, 4e-2)
    ax2.legend(loc="upper left", framealpha=0.92, fontsize=8.0)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(FIG_DIR / "fig2_v1_adjudication_and_twoloop.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85))

    # Panel (a): Three-regime RGZ spectral-positivity no-go phase diagram
    x = np.linspace(0.0, 6.0, 300)
    y_up = x + 2.0
    y_dn = np.maximum(0.0, x - 2.0)

    ax1.fill_between(x, y_dn, np.minimum(y_up, 6.0), color="#fef3c7", alpha=0.85, label="Regime I: complex poles")
    ax1.fill_between(x, np.minimum(y_up, 6.0), 6.0, color="#fee2e2", alpha=0.80, label=r"Regime II: $R_- < 0$, $C(t)<0$ ($t>t_*$)")
    ax1.fill_between(x, 0.0, y_dn, color="#dbeafe", alpha=0.85, label=r"Regime III: $R_+ < 0$, $C>0$, $\det H_2<0$")
    ax1.plot(x, y_up, "-", color="#b91c1c", lw=1.4)
    ax1.plot(x[x >= 2.0], x[x >= 2.0] - 2.0, "-", color="#1d4ed8", lw=1.4)
    ax1.scatter([0.0, 0.0, 5.0], [0.0, 5.0, 0.0], s=42, color=["#92400e", "#b91c1c", "#1d4ed8"], zorder=5)
    ax1.text(2.4, 2.7, "Regime I\nComplex poles\n(oscillatory $C(t)$)", ha="center", va="center", fontsize=8.2, color="#92400e", fontweight="bold")
    ax1.text(1.45, 5.05, "Regime II\n$R_- < 0$\n$C(t)<0$ for $t>t_*$", ha="center", va="center", fontsize=8.1, color="#991b1b", fontweight="bold")
    ax1.text(4.55, 1.15, "Regime III\n$C(t)>0$ $\\forall t\\geq 0$\nyet $\\det H_2(\\tau)<0$", ha="center", va="center", fontsize=8.1, color="#1e3a8a", fontweight="bold")
    ax1.annotate("GZ scaling\n(0, 0)", (0.05, 0.08), xytext=(0.45, 1.15),
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#92400e"), fontsize=7.8, color="#92400e")
    ax1.set_xlabel(r"Dimensionless auxiliary mass $M^2 / \lambda^2$")
    ax1.set_ylabel(r"Dimensionless gluon mass $m^2 / \lambda^2$")
    ax1.set_title(r"(a) Universal RGZ Spectral-Positivity No-Go Diagram ($\lambda > 0$)")
    ax1.set_xlim(0.0, 6.0)
    ax1.set_ylim(0.0, 6.0)

    # Panel (b): Representative Schwinger functions C(t) and OS Hankel determinant
    t = np.linspace(0.0, 5.0, 400)
    # Regime I: GZ scaling M=0, m=0, lam=1 => C(t) = (1/(2*sqrt(2))) e^{-t/sqrt(2)} (cos(t/sqrt(2)) - sin(t/sqrt(2)))
    c_I = (1.0 / (2.0 * math.sqrt(2.0))) * np.exp(-t / math.sqrt(2.0)) * (np.cos(t / math.sqrt(2.0)) - np.sin(t / math.sqrt(2.0)))
    # Regime II: M2=0, m2=5, lam4=4 => rm=1, rp=4, C(t) = -(1/6)e^{-t} + (1/3)e^{-2t}
    c_II = -(1.0 / 6.0) * np.exp(-t) + (1.0 / 3.0) * np.exp(-2.0 * t)
    # Regime III: M2=5, m2=0, lam4=4 => rm=1, rp=4, C(t) = (2/3)e^{-t} - (1/12)e^{-2t}
    c_III = (2.0 / 3.0) * np.exp(-t) - (1.0 / 12.0) * np.exp(-2.0 * t)
    # Regime III 2x2 OS Hankel determinant (scaled x10 for visibility):
    det_H2_III = -(1.0 / 18.0) * (np.exp(-t) - np.exp(-2.0 * t)) ** 2

    ax2.axhline(0.0, color="#111827", lw=0.9)
    ax2.plot(t, c_I, lw=1.6, color="#d97706", label=r"Regime I (GZ scaling): $C_{\mathrm{I}}(t)$")
    ax2.plot(t, c_II, lw=1.6, color="#dc2626", label=r"Regime II ($t_*=\ln 2$): $C_{\mathrm{II}}(t)$")
    ax2.plot(t, c_III, lw=1.6, color="#1d4ed8", label=r"Regime III ($C_{\mathrm{III}}(t)>0$ $\forall t$)")
    ax2.plot(t, 20.0 * det_H2_III, "--", lw=1.6, color="#7c3aed", label=r"Regime III: $20\times \det H_2(\tau) < 0$")
    ax2.set_xlabel(r"Euclidean time $t$ (or lag $\tau$)")
    ax2.set_ylabel(r"Schwinger function $C(t)$ / $20\,\det H_2(\tau)$")
    ax2.set_title(r"(b) Positivity Violation Across All Three RGZ Regimes")
    ax2.set_xlim(0.0, 4.8)
    ax2.set_ylim(-0.14, 0.62)
    ax2.legend(loc="upper right", framealpha=0.92, fontsize=7.6)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(FIG_DIR / "fig3_rgz_spectral_positivity_nogo.pdf", bbox_inches="tight")
    plt.close(fig)


def main() -> int:
    make_fig1()
    make_fig2()
    make_fig3()
    print(f"Generated 3 vector PDF figures in {FIG_DIR}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
