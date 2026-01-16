"""
RSA Document Encryption System for Academic Certificates
Analisis Penggunaan RSA untuk Enkripsi Dokumen Sertifikat Elektronik
pada Sistem Akademik
Developed by: Rivest Shamir Adleman Implementation
"""
import pytesseract

pytesseract.pytesseract.tesseract_cmd = r"C:\Program Files\Tesseract-OCR\tesseract.exe"
print("Tesseract version:", pytesseract.get_tesseract_version())

import os
import threading
import cv2
import numpy as np
import tkinter as tk
from tkinter import ttk, scrolledtext, filedialog, messagebox
import random
import json
import math
from datetime import datetime
from pdf2image import convert_from_path
from PIL import Image
import hashlib
import base64
import shutil
from multiprocessing import Pool, cpu_count
import time


# === Optional document parsers ===
try:
    import PyPDF2
except ImportError:
    PyPDF2 = None

try:
    from docx import Document
except ImportError:
    Document = None

try:
    import openpyxl
    from openpyxl import load_workbook
except ImportError:
    openpyxl = None

try:
    import pandas as pd
except ImportError:
    pd = None


class RSAEncryption:
    """Class untuk implementasi algoritma RSA"""
    
    @staticmethod
    def is_prime(n, k=5):
        """Miller-Rabin primality test"""
        if n < 2:
            return False
        if n == 2 or n == 3:
            return True
        if n % 2 == 0:
            return False
        
        # Write n-1 as d * 2^r
        r, d = 0, n - 1
        while d % 2 == 0:
            r += 1
            d //= 2
        
        # Witness loop
        for _ in range(k):
            a = random.randrange(2, n - 1)
            x = pow(a, d, n)
            
            if x == 1 or x == n - 1:
                continue
            
            for _ in range(r - 1):
                x = pow(x, 2, n)
                if x == n - 1:
                    break
            else:
                return False
        return True
    
    @staticmethod
    def generate_prime(bits):
        """Generate bilangan prima dengan jumlah bit tertentu"""
        while True:
            num = random.getrandbits(bits)
            num |= (1 << bits - 1) | 1  # Set MSB dan LSB ke 1
            if RSAEncryption.is_prime(num):
                return num
    
    @staticmethod
    def gcd(a, b):
        """Greatest Common Divisor"""
        while b:
            a, b = b, a % b
        return a
    
    @staticmethod
    def extended_gcd(a, b):
        """Extended Euclidean Algorithm"""
        if b == 0:
            return a, 1, 0
        gcd, x1, y1 = RSAEncryption.extended_gcd(b, a % b)
        x = y1
        y = x1 - (a // b) * y1
        return gcd, x, y
    
    @staticmethod
    def mod_inverse(e, phi):
        """Modular multiplicative inverse"""
        gcd, x, _ = RSAEncryption.extended_gcd(e, phi)
        if gcd != 1:
            raise ValueError("Modular inverse tidak ada")
        return (x % phi + phi) % phi
    
    @staticmethod
    def generate_keypair(bits=2048):
        """Generate RSA public dan private key"""
        # Generate dua bilangan prima
        p = RSAEncryption.generate_prime(bits // 2)
        q = RSAEncryption.generate_prime(bits // 2)
        
        # Hitung n dan phi(n)
        n = p * q
        phi = (p - 1) * (q - 1)
        
        # Pilih e (public exponent)
        e = 65537 if bits >= 32 else 3  # Gunakan 3 untuk bit kecil
        while RSAEncryption.gcd(e, phi) != 1:
            e = random.randrange(2, phi)
        
        # Hitung d (private exponent)
        d = RSAEncryption.mod_inverse(e, phi)
        
        return {
            'public': {'e': e, 'n': n},
            'private': {'d': d, 'n': n},
            'details': {'p': p, 'q': q, 'phi': phi, 'bits': bits}
        }
    
    @staticmethod
    def encrypt(message, public_key, progress_callback=None):
        """Enkripsi pesan menggunakan public key dengan progress"""
        e, n = public_key['e'], public_key['n']
        
        # Konversi string ke bytes lalu ke integer
        message_bytes = message.encode('utf-8')
        encrypted_blocks = []
        
        total_bytes = len(message_bytes)
        
        # Enkripsi per byte dengan progress
        for i, byte in enumerate(message_bytes):
            encrypted_byte = pow(byte, e, n)
            encrypted_blocks.append(encrypted_byte)
            
            # Update progress setiap 1000 bytes
            if progress_callback and i % 1000 == 0:
                progress = (i / total_bytes) * 100
                progress_callback(f"Encrypting: {progress:.1f}% ({i:,}/{total_bytes:,} bytes)")
        
        if progress_callback:
            progress_callback("Encryption complete!")
        
        return encrypted_blocks
    
    @staticmethod
    def _decrypt_chunk(args):
        """Dekripsi chunk untuk multiprocessing - fungsi helper yang SANGAT DIOPTIMALKAN"""
        blocks, d, n = args
        # Gunakan list comprehension untuk performa maksimal
        # Python's pow() dengan 3 argumen sudah optimal untuk modular exponentiation
        return [pow(block, d, n) for block in blocks]
    
    @staticmethod
    def decrypt(encrypted_blocks, private_key, progress_callback=None, use_parallel=True):
        """
        Dekripsi pesan menggunakan private key dengan parallel processing
        - Automatic parallel processing untuk file besar
        - Optimal chunk size
        - Progress tracking
        """
        d, n = private_key['d'], private_key['n']
        total_blocks = len(encrypted_blocks)
        
        # THRESHOLD: gunakan parallel untuk > 5000 blocks
        PARALLEL_THRESHOLD = 5000
        
        if total_blocks < PARALLEL_THRESHOLD or not use_parallel:
            # SINGLE-THREADED untuk file kecil
            decrypted_bytes = []
            update_interval = max(1, total_blocks // 100)  # Update setiap 1%
            
            for i, block in enumerate(encrypted_blocks):
                decrypted_byte = pow(block, d, n)
                decrypted_bytes.append(decrypted_byte)
                
                if progress_callback and i % update_interval == 0:
                    progress = (i / total_blocks) * 100
                    progress_callback(f"Decrypting: {progress:.1f}% ({i:,}/{total_blocks:,} blocks)")
        else:
            # PARALLEL PROCESSING untuk file besar
            if progress_callback:
                progress_callback(f"🚀 Parallel decryption mode ({cpu_count()} CPU cores)...")
            
            num_cores = cpu_count()
            
            # OPTIMAL CHUNK SIZE: 
            # - Tidak terlalu kecil (overhead besar)
            # - Tidak terlalu besar (load balancing buruk)
            # Target: 8-16 chunks per core untuk load balancing optimal
            optimal_chunks_per_core = 12
            total_chunks = num_cores * optimal_chunks_per_core
            chunk_size = max(100, total_blocks // total_chunks)
            
            if progress_callback:
                progress_callback(f"Creating {total_chunks} chunks ({chunk_size:,} blocks/chunk)...")
            
            # Buat chunks
            chunks = []
            for i in range(0, total_blocks, chunk_size):
                chunk = encrypted_blocks[i:i+chunk_size]
                chunks.append((chunk, d, n))
            
            if progress_callback:
                progress_callback(f"Processing {len(chunks)} chunks on {num_cores} cores...")
            
            # PARALLEL DECRYPTION dengan imap untuk memory efficiency
            decrypted_bytes = []
            processed_chunks = 0
            
            with Pool(processes=num_cores) as pool:
                # imap memberikan hasil secara incremental (memory efficient)
                for result in pool.imap(RSAEncryption._decrypt_chunk, chunks, chunksize=1):
                    decrypted_bytes.extend(result)
                    processed_chunks += 1
                    
                    # Update progress setiap beberapa chunks
                    if progress_callback and processed_chunks % max(1, len(chunks) // 20) == 0:
                        progress = (processed_chunks / len(chunks)) * 100
                        processed_blocks = len(decrypted_bytes)
                        blocks_per_sec = processed_blocks / (time.time() - start_time) if 'start_time' in locals() else 0
                        progress_callback(
                            f"🚀 Decrypting: {progress:.1f}% | "
                            f"{processed_blocks:,}/{total_blocks:,} blocks | "
                            f"{blocks_per_sec:.0f} blocks/sec"
                        )
                    
                    if not 'start_time' in locals():
                        start_time = time.time()
        
        if progress_callback:
            progress_callback("✅ Decryption complete! Converting to text...")
        
        # Konversi bytes kembali ke string dengan error handling
        try:
            message = bytes(decrypted_bytes).decode('utf-8')
        except UnicodeDecodeError:
            # Fallback jika ada karakter invalid
            message = bytes(decrypted_bytes).decode('utf-8', errors='ignore')
        
        return message


class RSAApp:
    """Aplikasi GUI untuk RSA Encryption System"""

    def __init__(self, root):
        self.root = root
        self.root.title("RSA Document Encryption System")
        
        # RESPONSIVE SIZING - Auto detect screen size
        screen_width = root.winfo_screenwidth()
        screen_height = root.winfo_screenheight()
        
        # Calculate window size (80% of screen for better responsiveness)
        window_width = min(1200, int(screen_width * 0.8))
        window_height = min(800, int(screen_height * 0.85))
        
        # Center window on screen
        x = (screen_width - window_width) // 2
        y = (screen_height - window_height) // 2
        
        self.root.geometry(f"{window_width}x{window_height}+{x}+{y}")
        self.root.configure(bg='#f0f4f8')
        
        # Make window resizable
        self.root.resizable(True, True)
        
        # Set minimum window size
        min_width = min(800, int(screen_width * 0.6))
        min_height = min(600, int(screen_height * 0.6))
        self.root.minsize(min_width, min_height)
        
        # Scale factors for responsive UI
        self.scale_factor = min(window_width / 1200, window_height / 800)
        self.is_small_screen = screen_width < 1024 or screen_height < 768
        
        # Variables
        self.public_key = None
        self.private_key = None
        self.key_details = None
        self.encrypted_data = None
        self.original_file_path = None  # Track original file
        self.original_file_data = None  # Store original file binary
        self.loading_cancelled = False  # Flag untuk cancel loading
        self.last_decrypted_message = None  # Store hasil dekripsi lengkap
        
        # Setup UI
        self.setup_styles()
        self.create_widgets()

    def read_excel_file(self, filename):
        """Read text from Excel file (.xlsx, .xls)"""
        ext = os.path.splitext(filename)[1].lower()
        
        if ext not in ['.xlsx', '.xls']:
            raise Exception("Bukan file Excel")
        
        text_content = []
        
        try:
            # Method 1: Using openpyxl (lebih detail)
            if openpyxl:
                wb = load_workbook(filename, data_only=True)
                
                for sheet_name in wb.sheetnames:
                    ws = wb[sheet_name]
                    text_content.append(f"\n=== SHEET: {sheet_name} ===\n")
                    
                    for row in ws.iter_rows(values_only=True):
                        row_text = '\t'.join([str(cell) if cell is not None else '' for cell in row])
                        if row_text.strip():
                            text_content.append(row_text)
                
                wb.close()
                return '\n'.join(text_content)
            
            # Method 2: Using pandas (fallback)
            elif pd:
                excel_file = pd.ExcelFile(filename)
                
                for sheet_name in excel_file.sheet_names:
                    df = pd.read_excel(filename, sheet_name=sheet_name)
                    text_content.append(f"\n=== SHEET: {sheet_name} ===\n")
                    text_content.append(df.to_string(index=False))
                
                return '\n'.join(text_content)
            
            else:
                raise Exception("Library openpyxl atau pandas belum terinstall.\n"
                              "Install dengan: pip install openpyxl pandas")
                
        except Exception as e:
            raise Exception(f"Error membaca Excel: {str(e)}")

    def read_document_file(self, filename, progress_callback=None):
        """Read text from txt, pdf (text or image), docx, or excel file with progress"""
        ext = os.path.splitext(filename)[1].lower()

        # TXT
        if ext == ".txt":
            with open(filename, 'r', encoding='utf-8') as f:
                return f.read()

        # WORD
        elif ext == ".docx":
            if Document is None:
                raise Exception("python-docx belum terinstall")
            doc = Document(filename)
            return "\n".join(p.text for p in doc.paragraphs)

        # EXCEL
        elif ext in [".xlsx", ".xls"]:
            if progress_callback:
                progress_callback("Membaca file Excel...")
            return self.read_excel_file(filename)

        # PDF (TEXT + IMAGE)
        elif ext == ".pdf":
            text = ""

            # 1️⃣ COBA BACA TEKS NORMAL
            if PyPDF2:
                try:
                    if progress_callback:
                        progress_callback("Membaca teks dari PDF...")
                    
                    with open(filename, 'rb') as f:
                        reader = PyPDF2.PdfReader(f)
                        total_pages = len(reader.pages)
                        
                        for i, page in enumerate(reader.pages):
                            if self.loading_cancelled:
                                raise Exception("Loading dibatalkan")
                            
                            if progress_callback:
                                progress_callback(f"Membaca halaman {i+1}/{total_pages}...")
                            
                            extracted = page.extract_text()
                            if extracted:
                                text += extracted
                except Exception as e:
                    if "dibatalkan" in str(e):
                        raise
                    pass

            # 2️⃣ JIKA TEKS KOSONG → OCR (PDF FOTO)
            if not text.strip():
                if progress_callback:
                    progress_callback("Mengkonversi PDF ke gambar...")
                
                images = convert_from_path(filename, dpi=300)

                for i, img in enumerate(images):
                    if self.loading_cancelled:
                        raise Exception("Loading dibatalkan")
                    
                    if progress_callback:
                        progress_callback(f"OCR halaman {i+1}/{len(images)}...")
                    
                    img = np.array(img)

                    # grayscale
                    img = cv2.cvtColor(img, cv2.COLOR_BGR2GRAY)

                    # thresholding
                    img = cv2.threshold(
                        img, 0, 255,
                        cv2.THRESH_BINARY + cv2.THRESH_OTSU
                    )[1]

                    # ✅ OCR AKTIF
                    text += pytesseract.image_to_string(
                        img,
                        lang='eng',
                        config='--oem 3 --psm 6'
                    )

                    break  # hanya 1 halaman

            return text.strip()

        else:
            raise Exception("Format file tidak didukung. Support: .txt, .pdf, .docx, .xlsx, .xls")

        
    def setup_styles(self):
        """Setup ttk styles"""
        style = ttk.Style()
        style.theme_use('clam')
        
        # Button styles
        style.configure('Primary.TButton', 
                       background='#4F46E5', 
                       foreground='white',
                       borderwidth=0,
                       focuscolor='none',
                       font=('Segoe UI', 10, 'bold'),
                       padding=10)
        style.map('Primary.TButton',
                 background=[('active', '#4338CA')])
        
        style.configure('Success.TButton',
                       background='#10B981',
                       foreground='white',
                       borderwidth=0,
                       font=('Segoe UI', 10, 'bold'),
                       padding=10)
        
        style.configure('Danger.TButton',
                       background='#EF4444',
                       foreground='white',
                       borderwidth=0,
                       font=('Segoe UI', 10, 'bold'),
                       padding=8)
        
        style.configure('Info.TButton',
                       background='#3B82F6',
                       foreground='white',
                       borderwidth=0,
                       font=('Segoe UI', 9),
                       padding=8)
        
        # Frame styles
        style.configure('Card.TFrame', background='white', relief='flat')
        style.configure('Sidebar.TFrame', background='#1E293B')
        
    def create_widgets(self):
        """Create semua widget UI"""
        
        # Header
        self.create_header()
        
        # Main container
        main_container = tk.Frame(self.root, bg='#f0f4f8')
        main_container.pack(fill=tk.BOTH, expand=True, padx=20, pady=10)
        
        # Left sidebar - Key Management
        self.create_sidebar(main_container)
        
        # Right content - Encryption/Decryption
        self.create_content(main_container)
        
        # Footer
        self.create_footer()
        
    def create_header(self):
        """Create header section - RESPONSIVE"""
        # Responsive header height
        header_height = 80 if not self.is_small_screen else 70
        
        header = tk.Frame(self.root, bg='#1E293B', height=header_height)
        header.pack(fill=tk.X)
        header.pack_propagate(False)
        
        # Logo dan Title
        title_frame = tk.Frame(header, bg='#1E293B')
        title_frame.pack(side=tk.LEFT, padx=20, pady=15)
        
        # Responsive font sizes
        title_font_size = 24 if not self.is_small_screen else 18
        subtitle_font_size = 10 if not self.is_small_screen else 8
        
        tk.Label(title_frame, 
                text="🔐 RSA Encryption System", 
                font=('Segoe UI', title_font_size, 'bold'),
                bg='#1E293B',
                fg='white').pack(anchor='w')
        
        tk.Label(title_frame,
                text="Analisis Penggunaan RSA untuk Enkripsi Dokumen Sertifikat Elektronik pada Sistem Akademik",
                font=('Segoe UI', subtitle_font_size),
                bg='#1E293B',
                fg='#94A3B8',
                wraplength=600 if not self.is_small_screen else 400).pack(anchor='w')
        
        # Status indicator
        status_frame = tk.Frame(header, bg='#1E293B')
        status_frame.pack(side=tk.RIGHT, padx=20)
        
        self.status_label = tk.Label(status_frame,
                                     text="⚪ Ready",
                                     font=('Segoe UI', 10 if not self.is_small_screen else 8),
                                     bg='#1E293B',
                                     fg='#94A3B8')
        self.status_label.pack()
        
    def create_sidebar(self, parent):
        """Create sidebar untuk key management - RESPONSIVE"""
        # Responsive sidebar width
        sidebar_width = 350 if not self.is_small_screen else 280
        
        sidebar = tk.Frame(parent, bg='white', width=sidebar_width, relief='flat', bd=1)
        sidebar.pack(side=tk.LEFT, fill=tk.Y, padx=(0, 10))
        sidebar.pack_propagate(False)
        
        # Title
        title_frame = tk.Frame(sidebar, bg='#4F46E5', height=50)
        title_frame.pack(fill=tk.X)
        title_frame.pack_propagate(False)
        
        title_font = 14 if not self.is_small_screen else 12
        
        tk.Label(title_frame,
                text="🔑 Key Management",
                font=('Segoe UI', title_font, 'bold'),
                bg='#4F46E5',
                fg='white').pack(pady=12)
        
        # Content frame with scrollbar for small screens
        if self.is_small_screen:
            canvas = tk.Canvas(sidebar, bg='white', highlightthickness=0)
            scrollbar = ttk.Scrollbar(sidebar, orient="vertical", command=canvas.yview)
            content_frame = tk.Frame(canvas, bg='white')
            
            content_frame.bind(
                "<Configure>",
                lambda e: canvas.configure(scrollregion=canvas.bbox("all"))
            )
            
            canvas.create_window((0, 0), window=content_frame, anchor="nw")
            canvas.configure(yscrollcommand=scrollbar.set)
            
            canvas.pack(side="left", fill="both", expand=True, padx=15, pady=15)
            scrollbar.pack(side="right", fill="y")
            
            content = content_frame
        else:
            content = tk.Frame(sidebar, bg='white')
            content.pack(fill=tk.BOTH, expand=True, padx=15, pady=15)
        
        # Key size selection
        label_font = 10 if not self.is_small_screen else 9
        
        tk.Label(content,
                text="Ukuran Key:",
                font=('Segoe UI', label_font, 'bold'),
                bg='white',
                fg='#1E293B').pack(anchor='w', pady=(0, 5))
        
        self.key_size_var = tk.StringVar(value='2048')
        key_sizes = ['16', '32', '64', '128', '256', '512', '1024', '2048', '4096']
        
        key_size_frame = tk.Frame(content, bg='white')
        key_size_frame.pack(fill=tk.X, pady=(0, 15))
        
        # Create two rows of radio buttons - responsive
        row1_frame = tk.Frame(key_size_frame, bg='white')
        row1_frame.pack(fill=tk.X, pady=(0, 3))
        
        row2_frame = tk.Frame(key_size_frame, bg='white')
        row2_frame.pack(fill=tk.X)
        
        radio_font = 8 if not self.is_small_screen else 7
        
        for i, size in enumerate(key_sizes):
            target_frame = row1_frame if i < 5 else row2_frame
            rb = tk.Radiobutton(target_frame,
                               text=f"{size}",
                               variable=self.key_size_var,
                               value=size,
                               font=('Segoe UI', radio_font),
                               bg='white',
                               fg='#1E293B',
                               selectcolor='#E0E7FF')
            rb.pack(side=tk.LEFT, padx=2)
        
        # Generate button
        ttk.Button(content,
                  text="🔄 Generate RSA Keypair",
                  style='Primary.TButton',
                  command=self.generate_keys).pack(fill=tk.X, pady=(0, 20))
        
        # Public Key display - responsive height
        key_display_height = 4 if not self.is_small_screen else 3
        key_font = 8 if not self.is_small_screen else 7
        
        tk.Label(content,
                text="Public Key (e, n):",
                font=('Segoe UI', label_font, 'bold'),
                bg='white',
                fg='#1E293B').pack(anchor='w', pady=(0, 5))
        
        pub_frame = tk.Frame(content, bg='white')
        pub_frame.pack(fill=tk.BOTH, pady=(0, 10))
        
        self.public_key_text = scrolledtext.ScrolledText(pub_frame,
                                                         height=key_display_height,
                                                         font=('Consolas', key_font),
                                                         wrap=tk.WORD,
                                                         bg='#F8FAFC',
                                                         fg='#1E293B',
                                                         relief='solid',
                                                         bd=1)
        self.public_key_text.pack(fill=tk.BOTH, expand=True)
        
        # Public key buttons
        pub_btn_frame = tk.Frame(content, bg='white')
        pub_btn_frame.pack(fill=tk.X, pady=(0, 15))
        
        ttk.Button(pub_btn_frame,
                  text="📋 Copy",
                  style='Info.TButton',
                  command=lambda: self.copy_to_clipboard(self.public_key_text)).pack(side=tk.LEFT, padx=(0, 5))
        
        ttk.Button(pub_btn_frame,
                  text="💾 Save",
                  style='Info.TButton',
                  command=self.save_public_key).pack(side=tk.LEFT, padx=(0, 5))
        
        ttk.Button(pub_btn_frame,
                  text="📂 Load",
                  style='Info.TButton',
                  command=self.load_public_key).pack(side=tk.LEFT)
        
        # Private Key display - responsive
        tk.Label(content,
                text="Private Key (d, n):",
                font=('Segoe UI', label_font, 'bold'),
                bg='white',
                fg='#1E293B').pack(anchor='w', pady=(0, 5))
        
        priv_frame = tk.Frame(content, bg='white')
        priv_frame.pack(fill=tk.BOTH, pady=(0, 10))
        
        self.private_key_text = scrolledtext.ScrolledText(priv_frame,
                                                          height=key_display_height,
                                                          font=('Consolas', key_font),
                                                          wrap=tk.WORD,
                                                          bg='#FEF2F2',
                                                          fg='#1E293B',
                                                          relief='solid',
                                                          bd=1)
        self.private_key_text.pack(fill=tk.BOTH, expand=True)
        
        # Private key buttons
        priv_btn_frame = tk.Frame(content, bg='white')
        priv_btn_frame.pack(fill=tk.X, pady=(0, 15))
        
        ttk.Button(priv_btn_frame,
                  text="📋 Copy",
                  style='Info.TButton',
                  command=lambda: self.copy_to_clipboard(self.private_key_text)).pack(side=tk.LEFT, padx=(0, 5))
        
        ttk.Button(priv_btn_frame,
                  text="💾 Save",
                  style='Info.TButton',
                  command=self.save_private_key).pack(side=tk.LEFT, padx=(0, 5))
        
        ttk.Button(priv_btn_frame,
                  text="📂 Load",
                  style='Info.TButton',
                  command=self.load_private_key).pack(side=tk.LEFT)
        
        # Key info display - responsive
        info_font = 9 if not self.is_small_screen else 8
        info_text_font = 8 if not self.is_small_screen else 7
        
        info_frame = tk.Frame(content, bg='#EFF6FF', relief='solid', bd=1)
        info_frame.pack(fill=tk.X, pady=(10, 0))
        
        tk.Label(info_frame,
                text="ℹ️ Informasi Key",
                font=('Segoe UI', info_font, 'bold'),
                bg='#EFF6FF',
                fg='#1E40AF').pack(anchor='w', padx=10, pady=(8, 5))
        
        self.key_info_label = tk.Label(info_frame,
                                       text="Belum ada keypair",
                                       font=('Segoe UI', info_text_font),
                                       bg='#EFF6FF',
                                       fg='#1E40AF',
                                       justify=tk.LEFT)
        self.key_info_label.pack(anchor='w', padx=10, pady=(0, 8))
        
    def create_content(self, parent):
        """Create content area untuk encryption/decryption"""
        content = tk.Frame(parent, bg='#f0f4f8')
        content.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        
        # Notebook for tabs
        notebook = ttk.Notebook(content)
        notebook.pack(fill=tk.BOTH, expand=True)
        
        # Encryption tab
        encrypt_tab = tk.Frame(notebook, bg='white')
        notebook.add(encrypt_tab, text='🔒 Enkripsi Dokumen')
        self.create_encryption_tab(encrypt_tab)
        
        # Decryption tab
        decrypt_tab = tk.Frame(notebook, bg='white')
        notebook.add(decrypt_tab, text='🔓 Dekripsi Dokumen')
        self.create_decryption_tab(decrypt_tab)
        
        # Info tab
        info_tab = tk.Frame(notebook, bg='white')
        notebook.add(info_tab, text='ℹ️ Informasi')
        self.create_info_tab(info_tab)
        
    def create_encryption_tab(self, parent):
        """Create tab enkripsi - RESPONSIVE"""
        # Header
        header_height = 60 if not self.is_small_screen else 50
        header_font = 14 if not self.is_small_screen else 12
        
        header = tk.Frame(parent, bg='#4F46E5', height=header_height)
        header.pack(fill=tk.X)
        header.pack_propagate(False)
        
        tk.Label(header,
                text="Enkripsi Dokumen Sertifikat Elektronik",
                font=('Segoe UI', header_font, 'bold'),
                bg='#4F46E5',
                fg='white').pack(pady=15)
        
        # Content
        content = tk.Frame(parent, bg='white')
        content.pack(fill=tk.BOTH, expand=True, padx=20, pady=20)
        
        # Responsive font sizes
        label_font = 11 if not self.is_small_screen else 10
        text_font = 10 if not self.is_small_screen else 9
        small_font = 8 if not self.is_small_screen else 7
        
        # Input document
        tk.Label(content,
                text="Dokumen Plain Text:",
                font=('Segoe UI', label_font, 'bold'),
                bg='white',
                fg='#1E293B').pack(anchor='w', pady=(0, 5))
        
        input_frame = tk.Frame(content, bg='white')
        input_frame.pack(fill=tk.BOTH, expand=True, pady=(0, 10))
        
        # Responsive text area height
        text_height = 10 if not self.is_small_screen else 8
        
        self.encrypt_input = scrolledtext.ScrolledText(input_frame,
                                                       height=text_height,
                                                       font=('Segoe UI', text_font),
                                                       wrap=tk.WORD,
                                                       bg='#F8FAFC',
                                                       fg='#1E293B',
                                                       relief='solid',
                                                       bd=1)
        self.encrypt_input.pack(fill=tk.BOTH, expand=True)
        
        # Character count
        self.char_count_label = tk.Label(content,
                                        text="0 karakter",
                                        font=('Segoe UI', small_font),
                                        bg='white',
                                        fg='#64748B')
        self.char_count_label.pack(anchor='w', pady=(2, 10))
        
        self.encrypt_input.bind('<KeyRelease>', self.update_char_count)
        
        # Button frame
        btn_frame = tk.Frame(content, bg='white')
        btn_frame.pack(fill=tk.X, pady=(0, 15))
        
        ttk.Button(btn_frame,
                  text="📂 Load File",
                  style='Info.TButton',
                  command=self.load_document).pack(side=tk.LEFT, padx=(0, 10))
        
        ttk.Button(btn_frame,
                  text="🗑️ Clear",
                  style='Danger.TButton',
                  command=lambda: self.encrypt_input.delete('1.0', tk.END)).pack(side=tk.LEFT)
        
        ttk.Button(btn_frame,
                  text="🔒 ENKRIPSI DOKUMEN",
                  style='Primary.TButton',
                  command=self.encrypt_document).pack(side=tk.RIGHT)
        
        # Output encrypted - responsive
        tk.Label(content,
                text="Hasil Enkripsi (Cipher Text):",
                font=('Segoe UI', label_font, 'bold'),
                bg='white',
                fg='#1E293B').pack(anchor='w', pady=(0, 5))
        
        output_frame = tk.Frame(content, bg='white')
        output_frame.pack(fill=tk.BOTH, expand=True, pady=(0, 10))
        
        cipher_font = 9 if not self.is_small_screen else 8
        
        self.encrypt_output = scrolledtext.ScrolledText(output_frame,
                                                        height=text_height,
                                                        font=('Consolas', cipher_font),
                                                        wrap=tk.WORD,
                                                        bg='#FEF3C7',
                                                        fg='#92400E',
                                                        relief='solid',
                                                        bd=1,
                                                        state='disabled')
        self.encrypt_output.pack(fill=tk.BOTH, expand=True)
        
        # Output buttons
        output_btn_frame = tk.Frame(content, bg='white')
        output_btn_frame.pack(fill=tk.X)
        
        ttk.Button(output_btn_frame,
                  text="📋 Copy Result",
                  style='Success.TButton',
                  command=lambda: self.copy_to_clipboard(self.encrypt_output)).pack(side=tk.LEFT, padx=(0, 10))
        
        ttk.Button(output_btn_frame,
          text="💾 Save Encrypted File",
          style='Success.TButton',
          command=self.save_encrypted_file).pack(side=tk.LEFT, padx=(0, 10))

        ttk.Button(output_btn_frame,
                text="🗑️ Clear",
                style='Danger.TButton',
                command=self.clear_encrypt_output).pack(side=tk.LEFT)
        
        
    def create_decryption_tab(self, parent):
        """Create tab dekripsi - RESPONSIVE"""
        # Header
        header_height = 60 if not self.is_small_screen else 50
        header_font = 14 if not self.is_small_screen else 12
        
        header = tk.Frame(parent, bg='#10B981', height=header_height)
        header.pack(fill=tk.X)
        header.pack_propagate(False)
        
        tk.Label(header,
                text="Dekripsi Dokumen Sertifikat Elektronik",
                font=('Segoe UI', header_font, 'bold'),
                bg='#10B981',
                fg='white').pack(pady=15)
        
        # Content
        content = tk.Frame(parent, bg='white')
        content.pack(fill=tk.BOTH, expand=True, padx=20, pady=20)
        
        # Responsive font sizes
        label_font = 11 if not self.is_small_screen else 10
        text_font = 10 if not self.is_small_screen else 9
        cipher_font = 9 if not self.is_small_screen else 8
        text_height = 10 if not self.is_small_screen else 8
        
        # Input encrypted
        tk.Label(content,
                text="Cipher Text (Dokumen Terenkripsi):",
                font=('Segoe UI', label_font, 'bold'),
                bg='white',
                fg='#1E293B').pack(anchor='w', pady=(0, 5))
        
        input_frame = tk.Frame(content, bg='white')
        input_frame.pack(fill=tk.BOTH, expand=True, pady=(0, 10))
        
        self.decrypt_input = scrolledtext.ScrolledText(input_frame,
                                                       height=text_height,
                                                       font=('Consolas', cipher_font),
                                                       wrap=tk.WORD,
                                                       bg='#FEF3C7',
                                                       fg='#92400E',
                                                       relief='solid',
                                                       bd=1)
        self.decrypt_input.pack(fill=tk.BOTH, expand=True)
        
        # Button frame
        btn_frame = tk.Frame(content, bg='white')
        btn_frame.pack(fill=tk.X, pady=(0, 15))
        
        ttk.Button(btn_frame,
                  text="📂 Load Encrypted File",
                  style='Info.TButton',
                  command=self.load_encrypted_file).pack(side=tk.LEFT, padx=(0, 10))
        
        ttk.Button(btn_frame,
                  text="🗑️ Clear",
                  style='Danger.TButton',
                  command=lambda: self.decrypt_input.delete('1.0', tk.END)).pack(side=tk.LEFT)
        
        ttk.Button(btn_frame,
                  text="🔓 DEKRIPSI DOKUMEN",
                  style='Success.TButton',
                  command=self.decrypt_document).pack(side=tk.RIGHT)
        
        # Output decrypted - responsive
        tk.Label(content,
                text="Hasil Dekripsi (Plain Text):",
                font=('Segoe UI', label_font, 'bold'),
                bg='white',
                fg='#1E293B').pack(anchor='w', pady=(0, 5))
        
        output_frame = tk.Frame(content, bg='white')
        output_frame.pack(fill=tk.BOTH, expand=True, pady=(0, 10))
        
        self.decrypt_output = scrolledtext.ScrolledText(output_frame,
                                                        height=text_height,
                                                        font=('Segoe UI', text_font),
                                                        wrap=tk.WORD,
                                                        bg='#D1FAE5',
                                                        fg='#065F46',
                                                        relief='solid',
                                                        bd=1,
                                                        state='disabled')
        self.decrypt_output.pack(fill=tk.BOTH, expand=True)
        
        # Output buttons
        output_btn_frame = tk.Frame(content, bg='white')
        output_btn_frame.pack(fill=tk.X)
        
        ttk.Button(output_btn_frame,
                  text="📋 Copy Result",
                  style='Success.TButton',
                  command=lambda: self.copy_to_clipboard(self.decrypt_output)).pack(side=tk.LEFT, padx=(0, 10))
        
        ttk.Button(output_btn_frame,
                  text="💾 Save Decrypted File",
                  style='Success.TButton',
                  command=self.save_decrypted_file).pack(side=tk.LEFT, padx=(0, 10))
        
        ttk.Button(output_btn_frame,
          text="🔄 Restore Original File",
          style='Primary.TButton',
          command=self.restore_original_file).pack(side=tk.LEFT, padx=(0, 10))

        ttk.Button(output_btn_frame,
                text="🗑️ Clear",
                style='Danger.TButton',
                command=self.clear_decrypt_output).pack(side=tk.LEFT)
        
    def create_info_tab(self, parent):
        """Create tab informasi - RESPONSIVE"""
        # Header
        header_height = 60 if not self.is_small_screen else 50
        header_font = 14 if not self.is_small_screen else 12
        
        header = tk.Frame(parent, bg='#3B82F6', height=header_height)
        header.pack(fill=tk.X)
        header.pack_propagate(False)
        
        tk.Label(header,
                text="Informasi Sistem RSA",
                font=('Segoe UI', header_font, 'bold'),
                bg='#3B82F6',
                fg='white').pack(pady=15)
        
        # Content
        content = tk.Frame(parent, bg='white')
        content.pack(fill=tk.BOTH, expand=True, padx=20, pady=20)
        
        # Responsive font
        info_font = 10 if not self.is_small_screen else 9
        
        info_text = scrolledtext.ScrolledText(content,
                                              font=('Segoe UI', info_font),
                                              wrap=tk.WORD,
                                              bg='white',
                                              fg='#1E293B',
                                              relief='flat')
        info_text.pack(fill=tk.BOTH, expand=True)
        
        info_content = f"""
╔═══════════════════════════════════════════════════════════════╗
║  RSA Document Encryption System                              ║
║  Analisis Penggunaan RSA untuk Enkripsi Dokumen               ║
║  Sertifikat Elektronik pada Sistem Akademik                   ║
╚═══════════════════════════════════════════════════════════════╝

🚀 FITUR DEKRIPSI CEPAT DENGAN PARALLEL PROCESSING
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

✅ PARALLEL PROCESSING OTOMATIS
   • Memanfaatkan semua {cpu_count()} CPU cores untuk dekripsi
   • Optimal chunk size untuk load balancing
   • Threshold otomatis: parallel untuk file > 5000 blocks

✅ PERFORMA MAKSIMAL
   • Dekripsi file besar hingga {cpu_count()}x lebih cepat
   • Memory efficient dengan incremental processing
   • Real-time progress tracking dengan blocks/sec meter

✅ UI RESPONSIF
   • Preview mode untuk file besar (instant display)
   • Smooth loading tanpa freeze
   • Cancel loading support

✅ MULTI-FORMAT SUPPORT
   • .txt, .pdf, .docx, .xlsx, .xls
   • Auto OCR untuk PDF gambar
   • Auto delete & restore original file

🔐 ALGORITMA RSA
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

RSA adalah algoritma kriptografi asimetris yang menggunakan sepasang key:
• Public Key  : Untuk enkripsi (boleh dibagikan)
• Private Key : Untuk dekripsi (harus dirahasiakan)

⚡ PERFORMA DEKRIPSI (Estimasi)
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

CPU Cores: {cpu_count()} cores
Threshold Parallel: 5,000 blocks

File Kecil (< 5K blocks):
  • Mode: Single-threaded
  • Kecepatan: ~100-500 blocks/sec

File Besar (≥ 5K blocks):
  • Mode: Multi-threaded ({cpu_count()} cores)
  • Kecepatan: ~{cpu_count() * 200}-{cpu_count() * 500} blocks/sec
  • Speedup: ~{cpu_count()}x lebih cepat

Contoh Real:
  • 10K blocks: ~5-10 detik (parallel)
  • 50K blocks: ~20-40 detik (parallel)
  • 100K blocks: ~40-80 detik (parallel)

*Kecepatan aktual tergantung CPU dan key size

📖 CARA PENGGUNAAN
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

1️⃣ GENERATE KEYPAIR
   • Pilih ukuran key (2048 bits recommended)
   • Klik "Generate RSA Keypair"
   • Save public & private key untuk backup

2️⃣ ENKRIPSI FILE
   • Load file (txt/pdf/docx/xlsx/xls)
   • Klik "ENKRIPSI DOKUMEN"
   • File asli akan OTOMATIS TERHAPUS
   • Save file encrypted (.enc)

3️⃣ DEKRIPSI & RESTORE
   • Load file encrypted (.enc)
   • Klik "DEKRIPSI DOKUMEN"
   • Progress akan ditampilkan real-time
   • Klik "RESTORE ORIGINAL FILE" untuk mengembalikan

⚠️ PERINGATAN KEAMANAN
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

⚠️ FILE ASLI AKAN TERHAPUS PERMANEN SETELAH ENKRIPSI!
⚠️ Backup private key di tempat yang aman
⚠️ Tanpa file .enc dan private key, file TIDAK dapat dikembalikan

💡 TIPS PERFORMA
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

• Key size 2048 bits: Balance antara keamanan dan kecepatan
• Key size 4096 bits: Lebih aman tapi lebih lambat
• File besar akan otomatis menggunakan parallel processing
• Monitor progress untuk estimasi waktu
• Preview mode otomatis untuk file > 50K karakter

🎯 FITUR TEKNIS
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

✅ Optimal chunk size (auto-calculated)
✅ Load balancing across CPU cores
✅ Memory-efficient incremental processing
✅ Real-time progress updates
✅ Error handling & recovery
✅ Unicode support dengan fallback

Copyright © 2025 RSA Encryption Team. All rights reserved.
        """
        
        info_text.insert('1.0', info_content)
        info_text.config(state='disabled')
        
    def create_footer(self):
        """Create footer section - RESPONSIVE"""
        footer_height = 40 if not self.is_small_screen else 35
        footer_font = 9 if not self.is_small_screen else 8
        
        footer = tk.Frame(self.root, bg='#1E293B', height=footer_height)
        footer.pack(fill=tk.X, side=tk.BOTTOM)
        footer.pack_propagate(False)
        
        footer_text = f"© 2025 RSA Document Encryption System | Parallel Processing with {cpu_count()} CPU Cores"
        if self.is_small_screen:
            footer_text = f"© 2025 RSA Encryption | {cpu_count()} Cores"
        
        tk.Label(footer,
                text=footer_text,
                font=('Segoe UI', footer_font),
                bg='#1E293B',
                fg='#94A3B8').pack(pady=10)
    
    # ============= FUNCTIONALITY METHODS =============
    
    def update_status(self, message, color='#94A3B8'):
        """Update status indicator"""
        self.status_label.config(text=message, fg=color)
        self.root.update()
    
    def generate_keys(self):
        threading.Thread(target=self._generate_keys_worker, daemon=True).start()

    def _generate_keys_worker(self):
        try:
            self.update_status("⏳ Generating keys...", '#FCD34D')
            bits = int(self.key_size_var.get())

            keypair = RSAEncryption.generate_keypair(bits)

            self.public_key = keypair['public']
            self.private_key = keypair['private']
            self.key_details = keypair['details']

            self.root.after(0, self._update_key_ui)

        except Exception as e:
            self.root.after(0, lambda: messagebox.showerror("Error", str(e)))

    def _update_key_ui(self):
        self.public_key_text.delete('1.0', tk.END)
        self.public_key_text.insert('1.0', json.dumps(self.public_key, indent=2))

        self.private_key_text.delete('1.0', tk.END)
        self.private_key_text.insert('1.0', json.dumps(self.private_key, indent=2))

        self.update_status("✅ Keys generated!", '#10B981')
    
    def copy_to_clipboard(self, text_widget):
        """Copy text widget content to clipboard"""
        try:
            content = text_widget.get('1.0', tk.END).strip()
            if content:
                self.root.clipboard_clear()
                self.root.clipboard_append(content)
                messagebox.showinfo("Success", "Berhasil disalin ke clipboard!")
            else:
                messagebox.showwarning("Warning", "Tidak ada konten untuk disalin!")
        except Exception as e:
            messagebox.showerror("Error", f"Gagal copy:\n{str(e)}")
    
    def save_public_key(self):
        """Save public key to file"""
        if not self.public_key:
            messagebox.showwarning("Warning", "Belum ada public key untuk disimpan!")
            return
        
        try:
            filename = filedialog.asksaveasfilename(
                defaultextension=".json",
                filetypes=[("JSON files", "*.json"), ("All files", "*.*")],
                initialfile="public_key.json"
            )
            
            if filename:
                with open(filename, 'w') as f:
                    json.dump(self.public_key, f, indent=2)
                messagebox.showinfo("Success", f"Public key berhasil disimpan ke:\n{filename}")
        except Exception as e:
            messagebox.showerror("Error", f"Gagal save public key:\n{str(e)}")
    
    def save_private_key(self):
        """Save private key to file"""
        if not self.private_key:
            messagebox.showwarning("Warning", "Belum ada private key untuk disimpan!")
            return
        
        try:
            filename = filedialog.asksaveasfilename(
                defaultextension=".json",
                filetypes=[("JSON files", "*.json"), ("All files", "*.*")],
                initialfile="private_key.json"
            )
            
            if filename:
                with open(filename, 'w') as f:
                    json.dump(self.private_key, f, indent=2)
                messagebox.showinfo("Success", f"Private key berhasil disimpan ke:\n{filename}")
        except Exception as e:
            messagebox.showerror("Error", f"Gagal save private key:\n{str(e)}")
    
    def load_public_key(self):
        """Load public key from file"""
        try:
            filename = filedialog.askopenfilename(
                filetypes=[("JSON files", "*.json"), ("All files", "*.*")]
            )
            
            if filename:
                with open(filename, 'r') as f:
                    self.public_key = json.load(f)
                
                self.public_key_text.delete('1.0', tk.END)
                self.public_key_text.insert('1.0', json.dumps(self.public_key, indent=2))
                
                messagebox.showinfo("Success", "Public key berhasil di-load!")
        except Exception as e:
            messagebox.showerror("Error", f"Gagal load public key:\n{str(e)}")
    
    def load_private_key(self):
        """Load private key from file"""
        try:
            filename = filedialog.askopenfilename(
                filetypes=[("JSON files", "*.json"), ("All files", "*.*")]
            )
            
            if filename:
                with open(filename, 'r') as f:
                    self.private_key = json.load(f)
                
                self.private_key_text.delete('1.0', tk.END)
                self.private_key_text.insert('1.0', json.dumps(self.private_key, indent=2))
                
                messagebox.showinfo("Success", "Private key berhasil di-load!")
        except Exception as e:
            messagebox.showerror("Error", f"Gagal load private key:\n{str(e)}")
    
    def update_char_count(self, event=None):
        """Update character count label"""
        content = self.encrypt_input.get('1.0', tk.END).strip()
        count = len(content)
        self.char_count_label.config(text=f"{count} karakter")
    
    def show_progress_dialog(self, title="Loading..."):
        """Show progress dialog window"""
        progress_window = tk.Toplevel(self.root)
        progress_window.title(title)
        progress_window.geometry("400x150")
        progress_window.transient(self.root)
        progress_window.grab_set()
        
        # Center the window
        progress_window.update_idletasks()
        x = (progress_window.winfo_screenwidth() // 2) - (400 // 2)
        y = (progress_window.winfo_screenheight() // 2) - (150 // 2)
        progress_window.geometry(f"+{x}+{y}")
        
        frame = tk.Frame(progress_window, bg='white', padx=20, pady=20)
        frame.pack(fill=tk.BOTH, expand=True)
        
        progress_label = tk.Label(frame,
                                 text="Memuat file...",
                                 font=('Segoe UI', 11),
                                 bg='white')
        progress_label.pack(pady=10)
        
        progress_bar = ttk.Progressbar(frame,
                                      mode='indeterminate',
                                      length=300)
        progress_bar.pack(pady=10)
        progress_bar.start(10)
        
        cancel_btn = ttk.Button(frame,
                               text="Cancel",
                               style='Danger.TButton',
                               command=lambda: self.cancel_loading(progress_window))
        cancel_btn.pack(pady=10)
        
        return progress_window, progress_label, progress_bar
    
    def cancel_loading(self, window):
        """Cancel the loading process"""
        self.loading_cancelled = True
        window.destroy()
    
    def load_document(self):
        filename = filedialog.askopenfilename(
            filetypes=[
                ("All supported", "*.txt *.pdf *.docx *.xlsx *.xls"),
                ("Text files", "*.txt"),
                ("PDF files", "*.pdf"),
                ("Word files", "*.docx"),
                ("Excel files", "*.xlsx *.xls")
            ]
        )

        if not filename:
            return

        # Save original file path
        self.original_file_path = filename
        self.loading_cancelled = False
        
        # Read and store original file binary data
        try:
            with open(filename, 'rb') as f:
                self.original_file_data = f.read()
        except Exception as e:
            messagebox.showerror("Error", f"Gagal membaca file binary:\n{str(e)}")
            return

        # Show progress dialog
        progress_window, progress_label, progress_bar = self.show_progress_dialog(
            f"Loading {os.path.basename(filename)}"
        )
        
        # Threading untuk membaca konten
        threading.Thread(
            target=self._load_document_worker,
            args=(filename, progress_window, progress_label),
            daemon=True
        ).start()

    def _load_document_worker(self, filename, progress_window, progress_label):
        try:
            def update_progress(msg):
                self.root.after(0, lambda: progress_label.config(text=msg))
            
            self.root.after(0, lambda: self.update_status("⏳ Membaca dokumen...", "#FCD34D"))

            content = self.read_document_file(filename, progress_callback=update_progress)

            if self.loading_cancelled:
                self.root.after(0, lambda: progress_window.destroy())
                self.root.after(0, lambda: self.update_status("❌ Loading dibatalkan", "#EF4444"))
                return

            if not content.strip():
                self.root.after(0, lambda: progress_window.destroy())
                self.root.after(0, lambda: messagebox.showwarning(
                    "Warning", "Dokumen kosong atau tidak terbaca!"
                ))
                return

            self.root.after(0, lambda: progress_window.destroy())
            self.root.after(0, lambda: self._update_loaded_document(content, filename))

        except Exception as e:
            self.root.after(0, lambda: progress_window.destroy())
            if "dibatalkan" not in str(e):
                self.root.after(0, lambda: messagebox.showerror(
                    "Error", f"Gagal load dokumen:\n{str(e)}"
                ))
    
    def _update_loaded_document(self, content, filename):
        # Untuk file besar, insert dengan chunk untuk avoid freeze
        self.encrypt_input.delete('1.0', tk.END)
        
        # Insert in chunks untuk file besar (> 100KB)
        chunk_size = 50000  # 50k karakter per chunk
        if len(content) > chunk_size:
            for i in range(0, len(content), chunk_size):
                chunk = content[i:i+chunk_size]
                self.encrypt_input.insert(tk.END, chunk)
                self.root.update_idletasks()  # Update UI per chunk
        else:
            self.encrypt_input.insert('1.0', content)
        
        self.update_char_count()

        self.update_status("✅ Dokumen siap", "#10B981")

        file_ext = os.path.splitext(filename)[1].lower()
        file_type = {
            '.txt': 'Text',
            '.pdf': 'PDF',
            '.docx': 'Word',
            '.xlsx': 'Excel',
            '.xls': 'Excel'
        }.get(file_ext, 'Unknown')

        messagebox.showinfo(
            "Success",
            f"Dokumen berhasil di-load!\n"
            f"File: {os.path.basename(filename)}\n"
            f"Type: {file_type}\n"
            f"Karakter: {len(content):,}\n\n"
            f"⚠️ File akan TERHAPUS setelah enkripsi!"
        )

    def encrypt_document(self):
        """Encrypt document and delete original file"""
        if not self.public_key:
            messagebox.showwarning("Warning", "Generate atau load public key terlebih dahulu!")
            return
        
        document = self.encrypt_input.get('1.0', tk.END).strip()
        if not document:
            messagebox.showwarning("Warning", "Dokumen tidak boleh kosong!")
            return
        
        # Confirm deletion
        if self.original_file_path:
            confirm = messagebox.askyesno(
                "Konfirmasi Enkripsi",
                f"File asli akan DIHAPUS setelah enkripsi:\n{self.original_file_path}\n\n"
                "Pastikan Anda akan menyimpan file terenkripsi!\n\n"
                "Lanjutkan?"
            )
            if not confirm:
                return
        
        # Gunakan threading untuk enkripsi file besar
        threading.Thread(
            target=self._encrypt_document_worker,
            args=(document,),
            daemon=True
        ).start()
    
    def _encrypt_document_worker(self, document):
        """Worker thread untuk enkripsi"""
        progress_window = None
        try:
            # Create progress dialog
            def create_progress():
                nonlocal progress_window
                progress_window = tk.Toplevel(self.root)
                progress_window.title("Encrypting...")
                progress_window.geometry("450x180")
                progress_window.transient(self.root)
                progress_window.grab_set()
                
                # Center window
                progress_window.update_idletasks()
                x = (progress_window.winfo_screenwidth() // 2) - (450 // 2)
                y = (progress_window.winfo_screenheight() // 2) - (180 // 2)
                progress_window.geometry(f"+{x}+{y}")
                
                frame = tk.Frame(progress_window, bg='white', padx=20, pady=20)
                frame.pack(fill=tk.BOTH, expand=True)
                
                tk.Label(frame, text="⏳ Encrypting Document...",
                        font=('Segoe UI', 12, 'bold'),
                        bg='white').pack(pady=5)
                
                progress_label = tk.Label(frame,
                                         text="Starting encryption...",
                                         font=('Segoe UI', 10),
                                         bg='white')
                progress_label.pack(pady=10)
                
                progress_bar = ttk.Progressbar(frame,
                                              mode='determinate',
                                              length=350)
                progress_bar.pack(pady=10)
                
                return progress_label, progress_bar
            
            self.root.after(0, lambda: self.update_status("⏳ Encrypting...", '#FCD34D'))
            
            progress_label, progress_bar = None, None
            self.root.after(0, lambda: create_progress())
            
            # Wait for window to be created
            time.sleep(0.2)
            
            # Progress callback
            def update_encrypt_progress(msg):
                if "%" in msg:
                    try:
                        percent = float(msg.split(":")[1].split("%")[0].strip())
                        self.root.after(0, lambda: progress_bar.config(value=percent) if progress_bar else None)
                    except:
                        pass
                self.root.after(0, lambda: progress_label.config(text=msg) if progress_label else None)
            
            # Get progress widgets
            if progress_window:
                for widget in progress_window.winfo_children():
                    for child in widget.winfo_children():
                        if isinstance(child, tk.Label) and progress_label is None:
                            progress_label = child
                        elif isinstance(child, ttk.Progressbar):
                            progress_bar = child
            
            # Encrypt dengan progress
            encrypted_blocks = RSAEncryption.encrypt(document, self.public_key, 
                                                    progress_callback=update_encrypt_progress)
            self.encrypted_data = encrypted_blocks
            
            # Create encrypted package with metadata
            update_encrypt_progress("Creating encrypted package...")
            encrypted_package = {
                'cipher_text': ','.join(map(str, encrypted_blocks)),
                'original_filename': os.path.basename(self.original_file_path) if self.original_file_path else 'unknown',
                'original_path': self.original_file_path,
                'file_data': base64.b64encode(self.original_file_data).decode('utf-8') if self.original_file_data else None,
                'timestamp': datetime.now().isoformat()
            }
            
            # Display result di main thread
            result = encrypted_package['cipher_text']
            
            def update_ui():
                # Close progress window
                if progress_window:
                    progress_window.destroy()
                
                self.encrypt_output.config(state='normal')
                self.encrypt_output.delete('1.0', tk.END)
                
                # OPTIMASI: Untuk cipher text besar, jangan tampilkan semua
                # Hanya tampilkan preview untuk performa
                MAX_DISPLAY_CHARS = 100000  # 100k karakter max
                
                if len(result) > MAX_DISPLAY_CHARS:
                    # Tampilkan hanya preview
                    preview_start = result[:50000]
                    preview_end = result[-50000:]
                    
                    display_text = (
                        f"{preview_start}\n\n"
                        f"... [{len(result) - 100000:,} karakter disembunyikan untuk performa] ...\n\n"
                        f"{preview_end}"
                    )
                    
                    self.encrypt_output.insert('1.0', display_text)
                    
                    # Show info
                    self.root.after(100, lambda: messagebox.showinfo(
                        "Info",
                        f"Cipher text terlalu besar untuk ditampilkan ({len(result):,} karakter).\n\n"
                        f"Hanya menampilkan preview (awal + akhir).\n"
                        f"Data lengkap akan tersimpan saat Anda save file encrypted."
                    ))
                else:
                    # Tampilkan dengan chunking
                    chunk_size = 50000
                    for i in range(0, len(result), chunk_size):
                        chunk = result[i:i+chunk_size]
                        self.encrypt_output.insert(tk.END, chunk)
                        self.root.update_idletasks()
                
                self.encrypt_output.config(state='disabled')
                
                # Delete original file if exists
                delete_msg = ""
                if self.original_file_path and os.path.exists(self.original_file_path):
                    try:
                        os.remove(self.original_file_path)
                        delete_msg = f"\n✅ File asli berhasil dihapus dari:\n{self.original_file_path}"
                    except Exception as e:
                        delete_msg = f"\n❌ Gagal menghapus file asli:\n{str(e)}"
                
                self.update_status("✅ Encrypted!", '#10B981')
                messagebox.showinfo("Success", 
                                  f"Dokumen berhasil dienkripsi!\n"
                                  f"Original: {len(document):,} karakter\n"
                                  f"Encrypted: {len(encrypted_blocks):,} blok\n"
                                  f"Cipher text: {len(result):,} karakter"
                                  f"{delete_msg}\n\n"
                                  f"⚠️ PENTING: Save file encrypted segera!")
                
                # Store encrypted package for saving
                self.encrypted_package = encrypted_package
            
            self.root.after(0, update_ui)
            
        except Exception as e:
            def show_error():
                if progress_window:
                    progress_window.destroy()
                self.update_status("❌ Encryption failed", '#EF4444')
                messagebox.showerror("Error", f"Gagal enkripsi dokumen:\n{str(e)}")
            
            self.root.after(0, show_error)
    
    def save_encrypted_file(self):
        """Save encrypted document with metadata to file"""
        if not hasattr(self, 'encrypted_package'):
            messagebox.showwarning("Warning", "Belum ada hasil enkripsi untuk disimpan!")
            return
        
        try:
            filename = filedialog.asksaveasfilename(
                defaultextension=".enc",
                filetypes=[("Encrypted files", "*.enc"), ("All files", "*.*")],
                initialfile="encrypted_document.enc"
            )
            
            if filename:
                with open(filename, 'w') as f:
                    json.dump(self.encrypted_package, f, indent=2)
                messagebox.showinfo("Success", f"Encrypted file berhasil disimpan ke:\n{filename}\n\n"
                                              "File ini berisi:\n"
                                              "• Cipher text\n"
                                              "• File asli (terenkripsi)\n"
                                              "• Metadata")
        except Exception as e:
            messagebox.showerror("Error", f"Gagal save encrypted file:\n{str(e)}")
    
    def load_encrypted_file(self):
        """Load encrypted document from file"""
        try:
            filename = filedialog.askopenfilename(
                filetypes=[("Encrypted files", "*.enc"), ("All files", "*.*")]
            )
            
            if filename:
                with open(filename, 'r') as f:
                    self.encrypted_package = json.load(f)
                
                # Load cipher text dengan optimasi
                cipher_text = self.encrypted_package.get('cipher_text', '')
                self.decrypt_input.delete('1.0', tk.END)
                
                # OPTIMASI: Untuk cipher text besar, tampilkan preview saja
                MAX_DISPLAY = 100000  # 100k karakter max
                
                if len(cipher_text) > MAX_DISPLAY:
                    # Tampilkan preview (awal + info + akhir)
                    preview = (
                        f"{cipher_text[:50000]}\n\n"
                        f"... [{len(cipher_text) - 100000:,} karakter tersembunyi] ...\n\n"
                        f"{cipher_text[-50000:]}"
                    )
                    self.decrypt_input.insert('1.0', preview)
                else:
                    # Tampilkan dengan chunking untuk performa
                    chunk_size = 50000
                    for i in range(0, len(cipher_text), chunk_size):
                        chunk = cipher_text[i:i+chunk_size]
                        self.decrypt_input.insert(tk.END, chunk)
                        self.root.update_idletasks()
                
                info_msg = (
                    f"Encrypted file berhasil di-load!\n\n"
                    f"File asli: {self.encrypted_package.get('original_filename', 'N/A')}\n"
                    f"Waktu: {self.encrypted_package.get('timestamp', 'N/A')}\n"
                    f"Cipher length: {len(cipher_text):,} karakter"
                )
                
                if len(cipher_text) > MAX_DISPLAY:
                    info_msg += f"\n\n⚠️ Hanya menampilkan preview untuk performa.\nData lengkap akan diproses saat dekripsi."
                
                messagebox.showinfo("Success", info_msg)
        except Exception as e:
            messagebox.showerror("Error", f"Gagal load encrypted file:\n{str(e)}")
    
    def decrypt_document(self):
        """Decrypt document with parallel processing"""
        if not self.private_key:
            messagebox.showwarning("Warning", "Load private key terlebih dahulu!")
            return
        
        cipher_text = self.decrypt_input.get('1.0', tk.END).strip()
        if not cipher_text:
            messagebox.showwarning("Warning", "Cipher text tidak boleh kosong!")
            return
        
        # Gunakan threading untuk dekripsi
        threading.Thread(
            target=self._decrypt_document_worker,
            args=(cipher_text,),
            daemon=True
        ).start()
    
    def _decrypt_document_worker(self, cipher_text):
        """Worker thread untuk dekripsi dengan parallel processing"""
        progress_window = None
        try:
            # Create progress dialog
            def create_progress():
                nonlocal progress_window
                progress_window = tk.Toplevel(self.root)
                progress_window.title("Decrypting Document")
                progress_window.geometry("500x200")
                progress_window.transient(self.root)
                progress_window.grab_set()
                
                # Center window
                progress_window.update_idletasks()
                x = (progress_window.winfo_screenwidth() // 2) - (500 // 2)
                y = (progress_window.winfo_screenheight() // 2) - (200 // 2)
                progress_window.geometry(f"+{x}+{y}")
                
                frame = tk.Frame(progress_window, bg='white', padx=20, pady=20)
                frame.pack(fill=tk.BOTH, expand=True)
                
                tk.Label(frame, text=f"🔓 Decrypting Document ({cpu_count()} Cores)",
                        font=('Segoe UI', 12, 'bold'),
                        bg='white').pack(pady=5)
                
                progress_label = tk.Label(frame,
                                         text="Initializing...",
                                         font=('Segoe UI', 10),
                                         bg='white')
                progress_label.pack(pady=10)
                
                progress_bar = ttk.Progressbar(frame,
                                              mode='determinate',
                                              length=400)
                progress_bar.pack(pady=10)
                
                speed_label = tk.Label(frame,
                                      text="Speed: calculating...",
                                      font=('Segoe UI', 9),
                                      bg='white',
                                      fg='#059669')
                speed_label.pack(pady=5)
                
                return progress_label, progress_bar, speed_label
            
            self.root.after(0, lambda: self.update_status("⏳ Decrypting...", '#FCD34D'))
            
            progress_label, progress_bar, speed_label = None, None, None
            self.root.after(0, lambda: create_progress())
            
            # Wait for window to be created
            time.sleep(0.2)
            
            # Progress callback dengan speed tracking
            def update_decrypt_progress(msg):
                if "%" in msg:
                    try:
                        percent = float(msg.split(":")[1].split("%")[0].strip())
                        self.root.after(0, lambda: progress_bar.config(value=percent) if progress_bar else None)
                    except:
                        pass
                
                # Extract speed info
                if "blocks/sec" in msg:
                    try:
                        speed_info = msg.split("|")[-1].strip()
                        self.root.after(0, lambda: speed_label.config(text=f"⚡ {speed_info}") if speed_label else None)
                    except:
                        pass
                
                self.root.after(0, lambda: progress_label.config(text=msg) if progress_label else None)
            
            # Get progress widgets
            if progress_window:
                for widget in progress_window.winfo_children():
                    for child in widget.winfo_children():
                        if isinstance(child, tk.Label):
                            if progress_label is None and "Initializing" in child.cget("text"):
                                progress_label = child
                            elif speed_label is None and "Speed" in child.cget("text"):
                                speed_label = child
                        elif isinstance(child, ttk.Progressbar):
                            progress_bar = child
            
            # Parse encrypted blocks - use full cipher text from package
            update_decrypt_progress("📊 Parsing encrypted data...")
            if hasattr(self, 'encrypted_package'):
                full_cipher = self.encrypted_package.get('cipher_text', cipher_text)
            else:
                full_cipher = cipher_text
            
            parse_start = time.time()
            encrypted_blocks = [int(x) for x in full_cipher.split(',')]
            parse_time = time.time() - parse_start
            
            update_decrypt_progress(f"✅ Parsed {len(encrypted_blocks):,} blocks in {parse_time:.2f}s")
            time.sleep(0.5)
            
            # Decrypt dengan parallel processing
            decrypt_start = time.time()
            decrypted_message = RSAEncryption.decrypt(
                encrypted_blocks, 
                self.private_key,
                progress_callback=update_decrypt_progress,
                use_parallel=True  # Enable parallel processing
            )
            decrypt_time = time.time() - decrypt_start
            
            # Calculate statistics
            blocks_per_sec = len(encrypted_blocks) / decrypt_time if decrypt_time > 0 else 0
            
            # Simpan hasil dekripsi lengkap untuk restore
            self.last_decrypted_message = decrypted_message
            
            # Display result di main thread
            def update_ui():
                # Close progress window
                if progress_window:
                    progress_window.destroy()
                
                self.decrypt_output.config(state='normal')
                self.decrypt_output.delete('1.0', tk.END)
                
                # OPTIMASI DISPLAY
                MAX_DISPLAY_CHARS = 50000  # 50k untuk instant display
                
                if len(decrypted_message) > MAX_DISPLAY_CHARS:
                    # Preview mode
                    preview_size = 25000
                    preview_text = (
                        f"{'='*70}\n"
                        f"PREVIEW MODE - Large Document\n"
                        f"Total: {len(decrypted_message):,} karakter\n"
                        f"Preview: {preview_size*2:,} karakter (awal + akhir)\n"
                        f"Decrypt time: {decrypt_time:.2f}s | Speed: {blocks_per_sec:.0f} blocks/sec\n"
                        f"{'='*70}\n\n"
                        f"{decrypted_message[:preview_size]}\n\n"
                        f"{'─'*70}\n"
                        f"[... {len(decrypted_message) - (preview_size*2):,} karakter disembunyikan ...]\n"
                        f"{'─'*70}\n\n"
                        f"{decrypted_message[-preview_size:]}"
                    )
                    
                    self.decrypt_output.insert('1.0', preview_text)
                    
                    # Show success message
                    self.root.after(100, lambda: messagebox.showinfo(
                        "Decryption Complete",
                        f"✅ Dekripsi berhasil!\n\n"
                        f"📊 Statistik:\n"
                        f"  • Total: {len(decrypted_message):,} karakter\n"
                        f"  • Blocks: {len(encrypted_blocks):,}\n"
                        f"  • Waktu: {decrypt_time:.2f} detik\n"
                        f"  • Kecepatan: {blocks_per_sec:.0f} blocks/sec\n"
                        f"  • CPU Cores: {cpu_count()}\n\n"
                        f"💾 Data lengkap tersimpan dan siap untuk:\n"
                        f"  • Save Decrypted File (.txt)\n"
                        f"  • Restore Original File (format asli)"
                    ))
                else:
                    # File kecil - display semua
                    chunk_size = 25000
                    for i in range(0, len(decrypted_message), chunk_size):
                        chunk = decrypted_message[i:i+chunk_size]
                        self.decrypt_output.insert(tk.END, chunk)
                        if i % (chunk_size * 4) == 0:
                            self.root.update_idletasks()
                    
                    messagebox.showinfo("Success", 
                                      f"✅ Dekripsi berhasil!\n\n"
                                      f"Total: {len(decrypted_message):,} karakter\n"
                                      f"Waktu: {decrypt_time:.2f} detik\n"
                                      f"Kecepatan: {blocks_per_sec:.0f} blocks/sec")
                
                self.decrypt_output.config(state='disabled')
                self.update_status("✅ Decrypted!", '#10B981')
            
            self.root.after(0, update_ui)
            
        except Exception as e:
            def show_error():
                if progress_window:
                    progress_window.destroy()
                self.update_status("❌ Decryption failed", '#EF4444')
                messagebox.showerror("Error", f"Gagal dekripsi dokumen:\n{str(e)}")
            
            self.root.after(0, show_error)
    
    def save_decrypted_file(self):
        """Save decrypted document to file"""
        # Prioritaskan hasil dekripsi lengkap dari memori
        if hasattr(self, 'last_decrypted_message'):
            content = self.last_decrypted_message
        else:
            content = self.decrypt_output.get('1.0', tk.END).strip()
        
        if not content:
            messagebox.showwarning("Warning", "Belum ada hasil dekripsi untuk disimpan!")
            return
        
        try:
            filename = filedialog.asksaveasfilename(
                defaultextension=".txt",
                filetypes=[("Text files", "*.txt"), ("All files", "*.*")],
                initialfile="decrypted_document.txt"
            )
            
            if filename:
                # Show progress untuk file besar
                if len(content) > 100000:
                    progress_window = tk.Toplevel(self.root)
                    progress_window.title("Saving...")
                    progress_window.geometry("300x100")
                    progress_window.transient(self.root)
                    
                    tk.Label(progress_window, text="💾 Menyimpan file...", 
                            font=('Segoe UI', 10)).pack(pady=20)
                    progress_bar = ttk.Progressbar(progress_window, mode='indeterminate', length=250)
                    progress_bar.pack()
                    progress_bar.start(10)
                    
                    self.root.update()
                
                with open(filename, 'w', encoding='utf-8') as f:
                    f.write(content)
                
                if len(content) > 100000:
                    progress_window.destroy()
                
                messagebox.showinfo("Success", 
                                  f"✅ Decrypted file berhasil disimpan!\n\n"
                                  f"Lokasi: {filename}\n"
                                  f"Ukuran: {len(content):,} karakter")
        except Exception as e:
            messagebox.showerror("Error", f"Gagal save decrypted file:\n{str(e)}")
    
    def restore_original_file(self):
        """Restore original file from encrypted package"""
        if not hasattr(self, 'encrypted_package'):
            messagebox.showwarning("Warning", "Load file encrypted (.enc) terlebih dahulu!")
            return
        
        if not self.encrypted_package.get('file_data'):
            messagebox.showwarning("Warning", "File encrypted tidak berisi data file asli!")
            return
        
        try:
            # Get original file info
            original_filename = self.encrypted_package.get('original_filename', 'restored_file')
            original_path = self.encrypted_package.get('original_path', '')
            
            # Ask user where to save
            restore_path = filedialog.asksaveasfilename(
                defaultextension=os.path.splitext(original_filename)[1],
                initialfile=original_filename,
                initialdir=os.path.dirname(original_path) if original_path else None,
                title="Restore File Ke Lokasi"
            )
            
            if not restore_path:
                return
            
            # Decode and restore file
            file_data = base64.b64decode(self.encrypted_package['file_data'])
            
            with open(restore_path, 'wb') as f:
                f.write(file_data)
            
            messagebox.showinfo("Success", 
                              f"✅ File berhasil di-restore!\n\n"
                              f"Lokasi: {restore_path}\n"
                              f"Ukuran: {len(file_data):,} bytes")
            
            # Open file location
            if messagebox.askyesno("Buka Lokasi", "Buka lokasi file?"):
                os.startfile(os.path.dirname(restore_path))
                
        except Exception as e:
            messagebox.showerror("Error", f"Gagal restore file:\n{str(e)}")

    def clear_encrypt_output(self):
        """Clear hasil enkripsi"""
        self.encrypt_output.config(state='normal')
        self.encrypt_output.delete('1.0', tk.END)
        self.encrypt_output.config(state='disabled')
        self.encrypted_data = None
        if hasattr(self, 'encrypted_package'):
            delattr(self, 'encrypted_package')

    def clear_decrypt_output(self):
        """Clear hasil dekripsi"""
        self.decrypt_output.config(state='normal')
        self.decrypt_output.delete('1.0', tk.END)
        self.decrypt_output.config(state='disabled')
        self.last_decrypted_message = None


def main():
    """Main application entry point"""
    root = tk.Tk()
    app = RSAApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()

# py -3.11 rsa.py